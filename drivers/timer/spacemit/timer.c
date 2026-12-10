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
#define TIMER_CLOCK_CTRL_OFF    0xC
#define TIMER_MATCH_OFF         0x10
#define TIMER_INT_ENABLE_OFF    0x60
#define TIMER_INT_CLEAR_OFF     0x70
#define TIMER_COUNT_OFF         0x90

#define TIMER_CLK_FREQ 3000000 /* See init() for source */

static volatile uint8_t *timer_regs;
#define REG_PTR(off) ((volatile uint32_t *)((timer_regs) + (off)))

static volatile uintptr_t apb_ctrl;

static inline void acknowledge_irq(void)
{
    /* 16.3.4.9. Timer Interrupt Clear Register
     * > The interrupt is cleared by writing to the respective bit position.*/
    *REG_PTR(TIMER_INT_CLEAR_OFF) = 0x1;
}

static inline void turn_interrupt_off(void)
{
    /* Section 16.3.4.8. Timer Interrupt Enable Register */
    *REG_PTR(TIMER_INT_ENABLE_OFF) = 0x0;
}

static inline void turn_interrupt_on(void)
{
    *REG_PTR(TIMER_INT_ENABLE_OFF) = 0x1;
}

static inline uint32_t read_counter(void)
{
    return *REG_PTR(TIMER_COUNT_OFF);
}

static inline uint64_t read_sys_counter() {
    uint64_t value;
    asm volatile("rdtime %0" : "=r"(value));
    return value;
}

static inline void turn_counter_off(void)
{
    /* Section 16.3.4.1. Timer Count Enable Register */
    *REG_PTR(TIMER_COUNT_ENABLE_OFF) = 0x0;

    /* Then, from that section:
     * > Changes do not take effect immediately because of
     *   synchronization across clock domains.
     * So we will need to wait for the counter to stop. Because otherwise, we would re-enable too fast
     * and the counter will never properly restart from zero. */
    uint32_t cycles_waited = 0;
    uint32_t count_before, count_after;
    do {
        count_before = read_counter();
        uint64_t sys_count_now = read_sys_counter();
        /* We wait for 2 periods, because integer maths round down, and we don't want to read the before and after
         * during a clock cycle which would make it seems like the counter stopped. */
        uint64_t wait_until_sys_count = sys_count_now + period_transform(2, CONFIG_TIMER_FREQUENCY, TIMER_CLK_FREQ);
        while (sys_count_now < wait_until_sys_count) {
            sys_count_now = read_sys_counter();
        }

        cycles_waited++;
        if (cycles_waited > 10) {
            LOG_TIMER_DRIVER_ERR("counter did not stop!\n");
            break;
        }

        count_after = read_counter();
    } while (count_before != count_after);
}

static inline void turn_counter_on(void)
{
    /* Note that the counter will be restarted from the "preload value". Which is zero on reset. */
    *REG_PTR(TIMER_COUNT_ENABLE_OFF) = 0x1;
}

static inline uint64_t get_sys_ticks_in_ns(void)
{
    return ticks_to_ns(read_sys_counter(), CONFIG_TIMER_FREQUENCY);
}

void set_timeout(uint64_t ns)
{
    turn_counter_off();
                                /* Max to prevent setting a comparator of zero
                                 * incase the requested timeout is below the resolution
                                 * of the counter */
    *REG_PTR(TIMER_MATCH_OFF) = MAX(
                                    /* Min to prevent a long time out overflowing the
                                     * the 32-bit register. */
                                    MIN(ns_to_ticks(ns, TIMER_CLK_FREQ), BIT(32) - 1),
                                    1
                                );
    turn_interrupt_on();
    turn_counter_on();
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

    turn_counter_off();

    /* The vendor's U-Boot does not set up the clock for the peripheral timer
     * block that we use here, so we need to set it up ourselves.
     * From the `timer@d4016000` node in DT, its clocks point to phandle <0x82>,
     * which is the APB clock controller `system-controller@d4015000`.
     *
     * Looking up "d4015000" in the manual points to section "17.4.1. Module Base Address",
     * matching row "APBCLOCK". Looking up that string points to section "17.4.2.3. APBCLOCK".
     * What we are interested in is under table "CLOCK/RESET CONTROL REGISTER FOR TIMER" of
     * section 17.4.2.3. The registers are in blocks for each of the timer block:
     * > Offset:0x34/0x44/0x11C/0x120/0x124/0x128/0x12C/0x130
     *
     * The DTS in sDDF and seL4 is a decompiled DTB, so it lost the clk original #define.
     * But if we look at the original k3.dtsi from the vendor SDK, we see that
     * this timer rely on `CLK_APBC_TIMERS1`. Since the timer blocks are indexed from zero,
     * offset 0x44 is what we will be interested in.
     * */
    volatile uint32_t *timer_clk_ctrl = (uint32_t *)(apb_ctrl + 0x44);
    *timer_clk_ctrl = BIT(0) /* FNCLK: Timers APB Bus Clock Enable */ |
                      BIT(1) /* APBCLK: Timers Functional Clock Enable */ |
                      (0x3 << 4) /* FNCLKSEL: select 3 MHz clk */;
    /* The clk maxs out at 12.8 MHz, but to reach that clk we need to set up upstream clks. */

    /* Section 16.3.4.4. Timer Clock Control Register
     * Select use clk from APB rather than the 32k crystal. */
    *REG_PTR(TIMER_CLOCK_CTRL_OFF) = 0x0;

    /* Section 16.3.4.2. Timer Count Mode Register
     * Select "free run" for timer #0 */
    *REG_PTR(TIMER_COUNT_MODE_OFF) = 0x1;

    turn_interrupt_off();
    acknowledge_irq();
    turn_counter_on();

    timeout_irq = device_resources.irqs[0].id;
}

void notified(sddf_channel ch)
{
    if (ch == timeout_irq) {
        /* acknowledge the interrupt and disable the timer */
        acknowledge_irq();
        turn_interrupt_off();
        process_timeouts(get_sys_ticks_in_ns());
    } else {
        LOG_TIMER_DRIVER_ERR("unexpected notification from channel %u\n", ch);
    }
    sddf_deferred_irq_ack(ch);
}

seL4_MessageInfo_t protected(sddf_channel ch, seL4_MessageInfo_t msginfo)
{
    switch (seL4_MessageInfo_get_label(msginfo)) {
    case SDDF_TIMER_GET_TIME: {
        sddf_set_mr(0, get_sys_ticks_in_ns());
        return seL4_MessageInfo_new(0, 0, 0, 1);
    }
    case SDDF_TIMER_SET_TIMEOUT: {
        uint64_t curr_time = get_sys_ticks_in_ns();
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
