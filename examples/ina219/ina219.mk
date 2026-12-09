#
# Copyright 2026, UNSW
#
# SPDX-License-Identifier: BSD-2-Clause
#
# This Makefile is copied into the build directory
# and operated on from there.
#

ifeq ($(strip $(MICROKIT_SDK)),)
$(error MICROKIT_SDK must be specified)
endif

ifeq ($(strip $(TOOLCHAIN)),)
	TOOLCHAIN := clang
endif

PYTHONPATH := ${SDDF}/tools/meta:${PYTHONPATH}
export PYTHONPATH

SUPPORTED_BOARDS := \
		serengeti

SDDF_CUSTOM_LIBC := 1
include ${SDDF}/tools/make/sddf.mk

LIBCO := $(SDDF)/libco
TOP := ${SDDF}/examples/ina219

IMAGES := i2c_virt.elf \
	  i2c_driver.elf \
	  client_ina.elf \
	  timer_driver.elf \
	  serial_driver.elf \
	  serial_virt_tx.elf
LDFLAGS := -L$(BOARD_DIR)/lib
LIBS := --start-group -lmicrokit -Tmicrokit.ld libsddf_util_debug.a --end-group
CFLAGS +=  -Wno-unused-function -I${TOP}

IMAGE_FILE = loader.img
REPORT_FILE = report.txt
SYSTEM_FILE = i2c.system

DTS := $(SDDF)/dts/$(MICROKIT_BOARD).dts
DTB := $(MICROKIT_BOARD).dtb
METAPROGRAM := $(TOP)/meta.py

CFLAGS += -I$(BOARD_DIR)/include \
	-I$(SDDF)/include \
	-I$(SDDF)/include/microkit \
	-I$(LIBCO) \
	-DLIBI2C_RAW \
	-MD \
	-MP


CLIENT_INA_OBJS := client_ina.o

VPATH := ${TOP}
all: $(IMAGE_FILE)

client_ina.o: client_ina.c

client_ina.elf: $(CLIENT_INA_OBJS) libco.a libsddf_util.a libi2c.a
	$(LD) $(LDFLAGS) $^ $(LIBS) -o $@

$(SYSTEM_FILE): $(METAPROGRAM) $(IMAGES) $(DTB)
	$(PYTHON) $(METAPROGRAM) --sddf $(SDDF) --board $(MICROKIT_BOARD) --dtb $(DTB) --output . --sdf $(SYSTEM_FILE)
	touch $@

$(IMAGE_FILE) $(REPORT_FILE): $(IMAGES) $(SYSTEM_FILE)
	$(MICROKIT_TOOL) $(SYSTEM_FILE) --search-path $(BUILD_DIR) --board $(MICROKIT_BOARD) --config $(MICROKIT_CONFIG) -o $(IMAGE_FILE) -r $(REPORT_FILE)

${IMAGES}: libsddf_util_debug.a
.PHONY: all compile clean

clean::
	rm -f *.elf
	find . -name '*.[do]' |xargs --no-run-if-empty rm

clobber:: clean
	rm -f ${REPORT_FILE} ${IMAGE_FILE} *.a .*cflags*

include ${LIBCO}/libco.mk
