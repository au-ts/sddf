#
# Copyright 2026, UNSW
#
# SPDX-License-Identifier: BSD-2-Clause
#
# This Makefile is copied into the build directory
# and operated on from there.
#


MICROKIT_TOOL ?= $(MICROKIT_SDK)/bin/microkit

SUPPORTED_BOARDS := \
			imx8mm_evk \
			imx8mp_evk \
			imx8mq_evk \
			imx8mp_iotgate \
			maaxboard \
			odroidc2 \
			odroidc4 \
			qemu_virt_aarch64 \
			qemu_virt_riscv64 \
			rock3b \
			rockpro64 \
			star64 \
			x86_64_generic \
			rpi4b_1gb \
			zcu102
TOOLCHAIN ?= clang
MICROKIT_CONFIG ?= debug
SYSTEM_FILE := vswitch.system
IMAGE_FILE := loader.img
REPORT_FILE := report.txt

SDDF_CUSTOM_LIBC := 1
include ${SDDF}/tools/make/sddf.mk

VSWITCH:= ${SDDF}/examples/vswitch
METAPROGRAM := $(VSWITCH)/meta.py

vpath %.c ${SDDF} ${VSWITCH}

IMAGES := eth_driver.elf client.elf network_virt_rx.elf \
	  network_virt_tx.elf network_copy.elf timer_driver.elf \
	  serial_driver.elf serial_virt_tx.elf network_vswitch.elf


CFLAGS += \
	  -Wno-unused-function \
	  -I$(BOARD_DIR)/include \
	  -I$(SDDF)/include/microkit \
	  -I$(SDDF)/include \
	  -I$(VSWITCH_INCLUDE)/lwip \
	  -I$(LWIPDIR)/include \
	  -I$(LWIPDIR)/include/ipv4 \
	  -I $(VSWITCH)/include \
	  -MP


# Suppress warning from lwIP
CFLAGS += -Wno-tautological-constant-out-of-range-compare

LDFLAGS := -L$(BOARD_DIR)/lib
LIBS := --start-group -lmicrokit -Tmicrokit.ld libsddf_util_debug.a \
	--end-group

VSWITCH_OBJS := client.o icmp.o

DEPS := $(VSWITCH_OBJS:.o=.d)

all: loader.img

client.elf: $(VSWITCH_OBJS) libsddf_util.a lib_sddf_lwip_client.a
	$(LD) $(LDFLAGS) $^ $(LIBS) -o $@

# Need to build libsddf_util_debug.a because it's included in LIBS
# for the unimplemented libc dependencies
${IMAGES}: libsddf_util_debug.a

$(SYSTEM_FILE): $(METAPROGRAM) $(IMAGES) $(DTB)
ifneq ($(strip $(DTS)),)
	$(PYTHON)\
		$(METAPROGRAM) --sddf $(SDDF) --board $(MICROKIT_BOARD) \
		--dtb $(DTB) --output . --sdf $(SYSTEM_FILE)
else
	$(PYTHON)\
		$(METAPROGRAM) --sddf $(SDDF) --board $(MICROKIT_BOARD) \
		--output . --sdf $(SYSTEM_FILE)
endif
	touch $@


${IMAGE_FILE} $(REPORT_FILE): $(IMAGES) $(SYSTEM_FILE)
	$(MICROKIT_TOOL) $(SYSTEM_FILE) --search-path $(BUILD_DIR) \
	--board $(MICROKIT_BOARD) --config $(MICROKIT_CONFIG) \
	-o $(IMAGE_FILE) -r $(REPORT_FILE)

qemu: $(IMAGE_FILE)
	$(QEMU) $(QEMU_ARCH_ARGS) $(QEMU_NET_ARGS) \
		-nographic \
		-netdev user,id=netdev0,\
		-global virtio-mmio.force-legacy=false \
		-d guest_errors -smp 4

clean::
	${RM} -f *.elf .depend* $
	find . -name \*.[do] |xargs --no-run-if-empty rm

clobber:: clean
	rm -f ${IMAGE_FILE} ${REPORT_FILE}

-include $(DEPS)
