/*
 * Copyright 2026, UNSW
 * SPDX-License-Identifier: BSD-2-Clause
 */

#include <stdint.h>
#include <os/sddf.h>
#include <sddf/timer/protocol.h>
#include <sddf/timer/config.h>
#include <sddf/timer/timer_driver.h>
#include <sddf/util/util.h>
#include <sddf/util/printf.h>
#include <sddf/resources/device.h>

/* Document referenced:
 * SpacemiT Key Stone K3 User Manual, 2026.12.08, V.1.16
 */

__attribute__((__section__(".device_resources"))) device_resources_t device_resources;

sddf_channel timeout_irq;



#define MAX_TIMEOUTS SDDF_TIMER_MAX_CLIENTS
static uint64_t timeouts[MAX_TIMEOUTS];

#define TIMER_COUNT_ENABLE_OFF  0x0
#define TIMER_COUNT_MODE_OFF    0x4
#define TIMER_COUNT_RESTART_OFF 0x8
#define TIMER_CLOCK_CTRL_OFF    0xC
#define TIMER_MATCH_OFF         0x10
#define TIMER_PRELOAD_CTRL_OFF  0x50
#define TIMER_INT_ENABLE_OFF    0x60
#define TIMER_INT_CLEAR_OFF     0x70
#define TIMER_STATUS_OFF        0x80
#define TIMER_COUNT_OFF         0x90

static volatile uint8_t *timer_regs;

#define REG_PTR(off) ((volatile uint32_t *)((timer_regs) + (off)))

static inline void clear_timer_status(void)
{
    /* Section 16.3.4.10. Timer Status Register
     * > They are cleared by writing a logical one to the corresponding bit position of TICLRn.
     */
    *REG_PTR(TIMER_STATUS_OFF) = BIT(0);
}

static inline void acknowledge_irq(void)
{
    /* 16.3.4.9. Timer Interrupt Clear Register
     * > The interrupt is cleared by writing to the respective bit position.*/
    *REG_PTR(TIMER_INT_CLEAR_OFF) = 0x7;
}

static inline void turn_interrupt_off(void)
{
    /* Section 16.3.4.8. Timer Interrupt Enable Register
     * Interrupts off. */
    *REG_PTR(TIMER_INT_ENABLE_OFF) = 0x0;
}

static inline void turn_interrupt_on(void)
{
    *REG_PTR(TIMER_INT_ENABLE_OFF) = 0x1;
}

static uint64_t read_sys_counter() {
    uint64_t value;
    asm volatile("rdtime %0" : "=r"(value));
    return value;
}

static inline uint64_t get_ticks_in_ns(void)
{
    return ticks_to_ns(read_sys_counter(), 24000000);
}

void set_timeout(uint64_t ns)
{
    uint32_t curr_tick = *REG_PTR(TIMER_COUNT_OFF);
    uint64_t ticks_delta = MAX(ns_to_ticks(ns, 12800000), BIT(32) - 1);
    uint32_t target_tick = curr_tick + ticks_delta;
    *REG_PTR(TIMER_MATCH_OFF) = target_tick;
}

static void process_timeouts(uint64_t curr_time)
{
    LOG_TIMER_DRIVER("process timeouts curr_time: %lu\n", curr_time);
    for (int i = 0; i < MAX_TIMEOUTS; i++) {
        if (timeouts[i] <= curr_time) {
            sddf_notify(device_resources.num_irqs + i);
            timeouts[i] = UINT64_MAX;
        }
    }

    uint64_t next_timeout = UINT64_MAX;
    for (int i = 0; i < MAX_TIMEOUTS; i++) {
        if (timeouts[i] < next_timeout) {
            LOG_TIMER_DRIVER("next timeout at %lu i=%d\n", timeouts[i], i);
            next_timeout = timeouts[i];
        }
    }

    if (next_timeout != UINT64_MAX) {
        uint64_t ns = next_timeout - curr_time;
        set_timeout(ns);
    }
}

void init()
{
    assert(device_resources_check_magic(&device_resources));
    assert(device_resources.num_irqs == 1);
    assert(device_resources.num_regions == 1);

    for (int i = 0; i < MAX_TIMEOUTS; i++) {
        timeouts[i] = UINT64_MAX;
    }

    timer_regs = device_resources.regions[0].region.vaddr;

    /* Section 16.3.4.1. Timer Count Enable Register
     * Disable the timers */
    *REG_PTR(TIMER_COUNT_ENABLE_OFF) = 0x0;

    /* Section 16.3.4.4. Timer Clock Control Register
     * Select "fast clock" for timer #0 */
    *REG_PTR(TIMER_CLOCK_CTRL_OFF) = 0x3;

    /* Section 16.3.4.2. Timer Count Mode Register
     * Select "free run" for timer #0 */
    *REG_PTR(TIMER_COUNT_MODE_OFF) = 0x1;

    turn_interrupt_off();
    acknowledge_irq();
    clear_timer_status();

    /* Turn on timer 0, it will count and wrap, but no interrupt
     * until we need it */
    *REG_PTR(TIMER_COUNT_ENABLE_OFF) = 0x1;

    timeout_irq = device_resources.irqs[0].id;
}

void notified(sddf_channel ch)
{
    if (ch == timeout_irq) {
        /* acknowledge the interrupt and disable the timer */
        acknowledge_irq();
        clear_timer_status();
        process_timeouts(get_ticks_in_ns());
    } else {
        LOG_TIMER_DRIVER_ERR("unexpected notification from channel %u\n", ch);
    }
    sddf_deferred_irq_ack(ch);
}

seL4_MessageInfo_t protected(sddf_channel ch, seL4_MessageInfo_t msginfo)
{
    switch (seL4_MessageInfo_get_label(msginfo)) {
    case SDDF_TIMER_GET_TIME: {
        sddf_set_mr(0, get_ticks_in_ns());
        return seL4_MessageInfo_new(0, 0, 0, 1);
    }
    case SDDF_TIMER_SET_TIMEOUT: {
        uint64_t curr_time = get_ticks_in_ns();
        uint64_t offset_ns = (uint64_t)(sddf_get_mr(0));
        timeouts[ch - device_resources.num_irqs] = curr_time + offset_ns;
        process_timeouts(curr_time);
        break;
    }
    default:
        LOG_TIMER_DRIVER_ERR("Unknown request %lu to timer from channel %u\n", seL4_MessageInfo_get_label(msginfo), ch);
        break;
    }

    return seL4_MessageInfo_new(0, 0, 0, 0);
}
