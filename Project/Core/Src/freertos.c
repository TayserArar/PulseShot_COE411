/* USER CODE BEGIN Header */
/*
 * freertos.c — CMSIS-RTOS v2
 * PulseShot Game - Enhanced Version
 * Features:
 * - MODE 1: Standard (Round-based, Difficulty selection, Scoring)
 * - MODE 2: Arcade / Time Attack (15s limit, Infinite targets, 2s timeout)
 * - Random LED sequence & start delays
 * - "Move Back!" warning before start
 */
/* USER CODE END Header */

/* Includes ------------------------------------------------------------------*/
#include "FreeRTOS.h"
#include "task.h"
#include "semphr.h"
#include "cmsis_os2.h"

#include "main.h"
#include "adc.h"
#include "i2c.h"
#include "tim.h"
#include "gpio.h"
#include "dma.h"

#include "lcd_i2c.h"

#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>

/* Private typedef -----------------------------------------------------------*/
typedef struct {
  uint8_t  mask;      /* bit0..3 -> LED1..LED4 */
  uint16_t on_ms;     /* >0 auto-off after on_ms; 0 = set & keep */
} led_cmd_t;

typedef struct {
    char* name;
    uint8_t  rounds;
    uint32_t timeout_ms;
    uint8_t  base_score;
} GameConfig_t;

/* Private define ------------------------------------------------------------*/
/* ======= Tuning ======= */
#define INTER_ROUND_MS      1500u
#define HIT_BEEP_MS         90u
#define MISS_BEEP_MS        250u
#define MENU_WAIT_MS        2500u

/* Standard Mode Limits */
#define MIN_DELAY_MS        500u
#define MAX_DELAY_MS        5000u

/* Arcade Mode Limits */
#define ARCADE_TOTAL_TIME_MS 15000u  /* 15 seconds total */
#define ARCADE_TARGET_TO_MS  2000u   /* 2 seconds per target */

/* ======= LDR thresholds ======= */
#define LDR_ON_TH           150u
#define LDR_OFF_TH          700u

/* ======= Pins ======= */
#define LED_GPIO            GPIOB
#define LED1_Pin            GPIO_PIN_0
#define LED2_Pin            GPIO_PIN_2
#define LED3_Pin            GPIO_PIN_3
#define LED4_Pin            GPIO_PIN_5

#define BTN_GPIO_Port       GPIOB
#define BTN_Pin             GPIO_PIN_10

#define BUZ_GPIO_Port       GPIOA
#define BUZ_Pin             GPIO_PIN_8

/* ======= ADC buffer ======= */
#define ADC_CH_COUNT        4u
__attribute__((aligned(32))) __IO uint16_t adcBuf[ADC_CH_COUNT * 2];

/* ======= Event flags ======= */
#define FLAG_ADC_HALF       (1u << 1)
#define FLAG_ADC_FULL       (1u << 2)

/* Private macro -------------------------------------------------------------*/
#define LDR_ACTIVE_HIGH 0

/* Private variables ---------------------------------------------------------*/
/* RTOS handles */
static osThreadId_t gameTaskHandle;
static osThreadId_t adcTaskHandle;
static osThreadId_t ledTaskHandle;

static osMessageQueueId_t ledQ;
static osEventFlagsId_t   sysFlags;
static osTimerId_t        buzzerTimer;
static osMutexId_t        lcdMutex;
static osSemaphoreId_t    btnSemHandle;

/* Task attributes */
static const osThreadAttr_t gameTaskAttr   = { .name="GameEngine", .priority=osPriorityHigh,        .stack_size=1024 };
static const osThreadAttr_t adcTaskAttr    = { .name="AdcSampler", .priority=osPriorityAboveNormal, .stack_size=768  };
static const osThreadAttr_t ledTaskAttr    = { .name="LedDriver",  .priority=osPriorityAboveNormal, .stack_size=512  };

/* State */
static volatile uint8_t  g_ldr_state = 0;
static volatile uint32_t g_btn_last_ms = 0;
static uint32_t rng_state = 0xA5A5BEEF;

/* Difficulty Presets (Standard Mode) */
const GameConfig_t LEVELS[3] = {
    { "Easy",   10,  2500, 1 },
    { "Medium", 10, 1500, 2 },
    { "Hard",   10, 800, 3 }
};

/* Private function prototypes -----------------------------------------------*/
void MX_FREERTOS_Init(void);

static void GameEngineTask(void *arg);
static void AdcSamplerTask(void *arg);
static void LedDriverTask(void *arg);
static void BuzzerOffCb(void *arg);

static inline void lcd_lock(void)   { if (lcdMutex) osMutexAcquire(lcdMutex, osWaitForever); }
static inline void lcd_unlock(void) { if (lcdMutex) osMutexRelease(lcdMutex); }

static void lcd_init_wrap(void);
static void lcd_clear_wrap(void);
static void lcd_set_cursor_wrap(uint8_t row, uint8_t col);
static void lcd_print_wrap(const char *s);

static inline void LedWriteMask(uint8_t mask);
static inline void buzzer_on(void)  { HAL_GPIO_WritePin(BUZ_GPIO_Port, BUZ_Pin, GPIO_PIN_SET); }
static inline void buzzer_off(void) { HAL_GPIO_WritePin(BUZ_GPIO_Port, BUZ_Pin, GPIO_PIN_RESET); }
static inline void beep(uint32_t ms);

static uint32_t lcg32(void);
static uint32_t get_random_range(uint32_t min, uint32_t max);

void HAL_GPIO_EXTI_Callback(uint16_t GPIO_Pin);
void HAL_ADC_ConvHalfCpltCallback(ADC_HandleTypeDef *hadc);
void HAL_ADC_ConvCpltCallback(ADC_HandleTypeDef *hadc);

static volatile uint16_t adc_last[4] = {0,0,0,0};
static volatile uint32_t btn_edge_count = 0;

/* Private functions ---------------------------------------------------------*/

static uint32_t lcg32(void)
{
  rng_state = (rng_state * 1664525UL + 1013904223UL);
  return rng_state;
}

static uint32_t get_random_range(uint32_t min, uint32_t max)
{
    if (min >= max) return min;
    return min + (lcg32() % (max - min + 1));
}

static inline void LedWriteMask(uint8_t mask)
{
  HAL_GPIO_WritePin(LED_GPIO, LED1_Pin, (mask & 0x01u) ? GPIO_PIN_SET : GPIO_PIN_RESET);
  HAL_GPIO_WritePin(LED_GPIO, LED2_Pin, (mask & 0x02u) ? GPIO_PIN_SET : GPIO_PIN_RESET);
  HAL_GPIO_WritePin(LED_GPIO, LED3_Pin, (mask & 0x04u) ? GPIO_PIN_SET : GPIO_PIN_RESET);
  HAL_GPIO_WritePin(LED_GPIO, LED4_Pin, (mask & 0x08u) ? GPIO_PIN_SET : GPIO_PIN_RESET);
}

static void lcd_init_wrap(void) { lcd_lock(); LCD_Init(); LCD_Clear(); lcd_unlock(); }
static void lcd_clear_wrap(void) { lcd_lock(); LCD_Clear(); lcd_unlock(); }
static void lcd_set_cursor_wrap(uint8_t row, uint8_t col) { lcd_lock(); LCD_SetCursor(row, col); lcd_unlock(); }
static void lcd_print_wrap(const char *s) { lcd_lock(); LCD_Print((char*)s); lcd_unlock(); }

static inline void beep(uint32_t ms){
  buzzer_on();
  if (buzzerTimer && (osTimerStart(buzzerTimer, ms) == osOK)) return;
  osDelay(ms);
  buzzer_off();
}

static void BuzzerOffCb(void *arg) { (void)arg; buzzer_off(); }

/* ========================= Public FreeRTOS init ============================ */
void MX_FREERTOS_Init(void)
{
  ledQ        = osMessageQueueNew(12, sizeof(led_cmd_t), NULL);
  sysFlags    = osEventFlagsNew(NULL);
  buzzerTimer = osTimerNew(BuzzerOffCb, osTimerOnce, NULL, NULL);
  lcdMutex    = osMutexNew(NULL);
  btnSemHandle = osSemaphoreNew(1, 0, NULL);

  adcTaskHandle    = osThreadNew(AdcSamplerTask, NULL, &adcTaskAttr);
  ledTaskHandle    = osThreadNew(LedDriverTask,  NULL, &ledTaskAttr);
  gameTaskHandle   = osThreadNew(GameEngineTask, NULL, &gameTaskAttr);

  HAL_NVIC_SetPriority(EXTI15_10_IRQn, 6, 0);
  HAL_NVIC_EnableIRQ(EXTI15_10_IRQn);
  HAL_NVIC_SetPriority(DMA1_Channel1_IRQn, 6, 0);
  HAL_NVIC_EnableIRQ(DMA1_Channel1_IRQn);

  buzzer_off();
  HAL_TIM_Base_Start(&htim2);
  HAL_ADC_Start_DMA(&hadc1, (uint32_t*)adcBuf, ADC_CH_COUNT * 2);
}

/* =============================== Tasks ===================================== */

static void GameEngineTask(void *arg)
{
  (void)arg;
  osDelay(1000);
  osDelay(50);
  lcd_init_wrap();
  for (;;)
  {
    /* --- STATE 0: START SCREEN --- */
    (void)osSemaphoreAcquire(btnSemHandle, 0); /* Flush */
    lcd_clear_wrap();
    lcd_set_cursor_wrap(0, 0); lcd_print_wrap("PulseShot");
    lcd_set_cursor_wrap(1, 0); lcd_print_wrap("Press to Start");
    osSemaphoreAcquire(btnSemHandle, osWaitForever);

    /* --- STATE 1: GAME MODE SELECTION --- */
    /* 0 = Standard, 1 = Arcade */
    uint8_t game_mode = 0;
    uint8_t selection_confirmed = 0;

    while (!selection_confirmed)
    {
        lcd_clear_wrap();
        lcd_set_cursor_wrap(0, 0);
        if (game_mode == 0) lcd_print_wrap("Mode: Standard");
        else                lcd_print_wrap("Mode: Arcade");

        lcd_set_cursor_wrap(1, 0); lcd_print_wrap("Click to Change");

        /* Wait for click or timeout */
        if (osSemaphoreAcquire(btnSemHandle, MENU_WAIT_MS) == osOK)
        {
            game_mode = !game_mode; /* Toggle 0 <-> 1 */
        }
        else
        {
            selection_confirmed = 1;
        }
    }

    /* --- STATE 2: CONFIGURATION (Conditional) --- */

    /* Common Variables */
    uint32_t total_score = 0;

    /* --- PATH A: STANDARD MODE --- */
    if (game_mode == 0)
    {
        /* Difficulty Selection Loop */
        uint8_t level_idx = 0;
        uint8_t level_confirmed = 0;

        while (!level_confirmed)
        {
            lcd_clear_wrap();
            lcd_set_cursor_wrap(0, 0);
            char buf[17];
            snprintf(buf, sizeof(buf), "Diff: %s", LEVELS[level_idx].name);
            lcd_print_wrap(buf);
            lcd_set_cursor_wrap(1, 0); lcd_print_wrap("Click to Change");

            if (osSemaphoreAcquire(btnSemHandle, MENU_WAIT_MS) == osOK)
            {
                level_idx = (level_idx + 1) % 3;
            }
            else
            {
                level_confirmed = 1;
            }
        }

        /* Standard Game Init */
        GameConfig_t cfg = LEVELS[level_idx];
        lcd_clear_wrap();
        lcd_set_cursor_wrap(0, 0); lcd_print_wrap(cfg.name);
        lcd_set_cursor_wrap(1, 0); lcd_print_wrap("Standard Mode");
        beep(200); osDelay(1500);

        /* Warning: Move Back */
        lcd_clear_wrap();
        lcd_set_cursor_wrap(0, 0); lcd_print_wrap("   MOVE BACK!   ");
        lcd_set_cursor_wrap(1, 0); lcd_print_wrap("Starting...");
        beep(500); /* Long beep to warn */
        osDelay(2500);

        /* Standard Game Loop */
        for (uint32_t round = 1; round <= cfg.rounds; ++round)
        {
            rng_state ^= __HAL_TIM_GET_COUNTER(&htim2);

            lcd_clear_wrap();
            lcd_set_cursor_wrap(0, 0);
            char line[17];
            snprintf(line, sizeof(line), "Rd %lu/%u Sc:%lu", (unsigned long)round, cfg.rounds, total_score);
            lcd_print_wrap(line);
            lcd_set_cursor_wrap(1, 0); lcd_print_wrap("Wait...");
            beep(40);

            uint32_t delay_time = get_random_range(MIN_DELAY_MS, MAX_DELAY_MS);
            osDelay(delay_time);

            uint8_t target = (uint8_t)(lcg32() % 4u);
            uint8_t target_mask = (uint8_t)(1u << target);
            led_cmd_t cmd = { .mask = target_mask, .on_ms = 0 };
            (void)osMessageQueuePut(ledQ, &cmd, 0, 0);

            lcd_set_cursor_wrap(1, 0); lcd_print_wrap("SHOOT!       ");

            __HAL_TIM_SET_COUNTER(&htim2, 0);
            uint32_t start_us = __HAL_TIM_GET_COUNTER(&htim2);
            uint32_t t0 = osKernelGetTickCount();
            uint8_t hit = 0;

            while ((osKernelGetTickCount() - t0) < cfg.timeout_ms)
            {
                if (g_ldr_state & target_mask) { hit = 1; break; }
                osDelay(1);
            }

            uint32_t elapsed_ms = (__HAL_TIM_GET_COUNTER(&htim2) - start_us) / 1000u;

            lcd_set_cursor_wrap(1, 0);
            if (hit)
            {
                uint8_t round_score = cfg.base_score;
                if (elapsed_ms < (cfg.timeout_ms / 2)) round_score += 2;
                total_score += round_score;

                char tbuf[17];
                snprintf(tbuf, sizeof(tbuf), "%lums +%u pts", elapsed_ms, round_score);
                lcd_print_wrap(tbuf);
                beep(HIT_BEEP_MS);
            }
            else
            {
                lcd_print_wrap("Miss!");
                beep(MISS_BEEP_MS);
            }
            cmd.mask = 0; cmd.on_ms = 0;
            (void)osMessageQueuePut(ledQ, &cmd, 0, 0);
            osDelay(INTER_ROUND_MS);
        }
    }

    /* --- PATH B: ARCADE MODE (TIME ATTACK) --- */
    else
    {
        lcd_clear_wrap();
        lcd_set_cursor_wrap(0, 0); lcd_print_wrap("Arcade Mode");
        lcd_set_cursor_wrap(1, 0); lcd_print_wrap("15 Sec Rush!");
        beep(200); osDelay(2000);

        /* Warning: Move Back */
        lcd_clear_wrap();
        lcd_set_cursor_wrap(0, 0); lcd_print_wrap("   MOVE BACK!   ");
        lcd_set_cursor_wrap(1, 0); lcd_print_wrap("Starting...");
        beep(500); /* Long beep to warn */
        osDelay(2500);

        uint32_t game_start_tick = osKernelGetTickCount();
        uint32_t game_end_tick = game_start_tick + ARCADE_TOTAL_TIME_MS;
        uint8_t last_target = 255; /* Invalid start */

        /* Arcade Loop */
        while (osKernelGetTickCount() < game_end_tick)
        {
            /* Calculate Remaining Time for Display */
            uint32_t now = osKernelGetTickCount();
            uint32_t remaining_sec = (game_end_tick - now) / 1000;
            if (remaining_sec > 15) remaining_sec = 0; /* Safety for overflow/end */

            lcd_clear_wrap();
            char head[17];
            snprintf(head, sizeof(head), "Time:%02lu Hits:%lu", remaining_sec, total_score);
            lcd_set_cursor_wrap(0, 0); lcd_print_wrap(head);

            /* Pick Target (Ensure different from last to avoid instant double-hit) */
            uint8_t target;
            do {
                rng_state ^= __HAL_TIM_GET_COUNTER(&htim2);
                target = (uint8_t)(lcg32() % 4u);
            } while (target == last_target);
            last_target = target;

            uint8_t target_mask = (uint8_t)(1u << target);

            /* Turn ON */
            led_cmd_t cmd = { .mask = target_mask, .on_ms = 0 };
            (void)osMessageQueuePut(ledQ, &cmd, 0, 0);

            /* Wait for Hit or Target Timeout (2s) or Game Over */
            uint32_t target_start = osKernelGetTickCount();
            uint8_t hit = 0;

            while ( (osKernelGetTickCount() - target_start) < ARCADE_TARGET_TO_MS )
            {
                /* Global Timeout Check inside loop */
                if (osKernelGetTickCount() >= game_end_tick) break;

                if (g_ldr_state & target_mask) {
                    hit = 1;
                    break;
                }
                osDelay(1); /* Fast poll */
            }

            /* Turn OFF immediately */
            cmd.mask = 0; cmd.on_ms = 0;
            (void)osMessageQueuePut(ledQ, &cmd, 0, 0);

            if (hit)
            {
                total_score++;
                beep(50); /* Short beep for speed */
            }
            else
            {
                /* Miss or Timeout - No beep or different beep?
                   Let's do silent miss for flow, or very short bad tone */
            }

            /* NO DELAY - Immediate Next Target */
        }
    }

    /* --- STATE 3: GAME OVER --- */
    lcd_clear_wrap();
    lcd_set_cursor_wrap(0, 0); lcd_print_wrap("Game Over");
    char sbuf[17];
    snprintf(sbuf, sizeof(sbuf), "Final Score: %lu", total_score);
    lcd_set_cursor_wrap(1, 0); lcd_print_wrap(sbuf);

    beep(100); osDelay(150); beep(100); osDelay(150); beep(300);
    osDelay(3000);
  }
}

/* =============================== TASKS ===================================== */

static void AdcSamplerTask(void *arg)
{
  (void)arg;
  uint8_t state = 0;

  for (;;)
  {
    uint32_t f = osEventFlagsWait(sysFlags, FLAG_ADC_HALF | FLAG_ADC_FULL, osFlagsWaitAny, osWaitForever);
    const uint16_t *blk = (f & FLAG_ADC_HALF) ? &adcBuf[0] : &adcBuf[ADC_CH_COUNT];

    for (uint8_t i = 0; i < ADC_CH_COUNT; ++i) {
      uint16_t v = blk[i];
      adc_last[i] = v;
      uint8_t bit = (1u << i);
    #if LDR_ACTIVE_HIGH
      if (!(state & bit)) { if (v >= LDR_ON_TH)  state |= bit; }
      else                { if (v <= LDR_OFF_TH) state &= (uint8_t)~bit; }
    #else
      if (!(state & bit)) { if (v <= LDR_ON_TH)  state |= bit; }
      else                { if (v >= LDR_OFF_TH) state &= (uint8_t)~bit; }
    #endif
    }
    g_ldr_state = state;
  }
}

static void LedDriverTask(void *arg)
{
  (void)arg;
  led_cmd_t cmd;
  for (;;)
  {
    if (osMessageQueueGet(ledQ, &cmd, NULL, osWaitForever) == osOK)
    {
      LedWriteMask(cmd.mask);
      if (cmd.on_ms > 0u)
      {
        osDelay(cmd.on_ms);
        LedWriteMask(0);
      }
    }
  }
}

/* ============================ HAL Callbacks ================================= */

void HAL_GPIO_EXTI_Callback(uint16_t GPIO_Pin)
{
  if (GPIO_Pin == BTN_Pin)
  {
    btn_edge_count++;
    uint32_t now = HAL_GetTick();

    if ((now - g_btn_last_ms) > 180u)
    {
      osSemaphoreRelease(btnSemHandle);
      g_btn_last_ms = now;
      rng_state ^= __HAL_TIM_GET_COUNTER(&htim2);
    }
  }
}

void HAL_ADC_ConvHalfCpltCallback(ADC_HandleTypeDef *hadc)
{
  if (hadc->Instance == ADC1) { (void)osEventFlagsSet(sysFlags, FLAG_ADC_HALF); }
}
void HAL_ADC_ConvCpltCallback(ADC_HandleTypeDef *hadc)
{
  if (hadc->Instance == ADC1) { (void)osEventFlagsSet(sysFlags, FLAG_ADC_FULL); }
}
