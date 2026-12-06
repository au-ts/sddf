#
# Copyright 2026, UNSW
#
# SPDX-License-Identifier: BSD-2-Clause

CPU := cortex-a57
# does the uart work with this?
include ${SDDF}/drivers/serial/ns16550a/serial_driver.mk
include ${SDDF}/drivers/timer/arm/timer_driver.mk