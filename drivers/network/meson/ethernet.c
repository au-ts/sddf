/*
 * Copyright 2023, UNSW
 * SPDX-License-Identifier: BSD-2-Clause
 */

#include <stdbool.h>
#include <stdint.h>
#include <os/sddf.h>
#include <sddf/resources/device.h>
#include <sddf/network/queue.h>
#include <sddf/network/config.h>
#include <sddf/util/fence.h>
#include <sddf/util/util.h>
#include <sddf/util/printf.h>

#include "ethernet.h"

__attribute__((__section__(".device_resources"))) device_resources_t device_resources;

__attribute__((__section__(".net_driver_config"))) net_driver_config_t config;

/* HW ring capacity must be a power of 2 */
#define RX_COUNT 256
#define TX_COUNT 256
#define MAX_COUNT MAX(RX_COUNT, TX_COUNT)

struct descriptor {
    uint32_t status;
    uint32_t cntl;
    uint32_t addr;
    uint32_t next;
};

typedef struct {
    uint32_t tail; /* index to insert at */
    uint32_t head; /* index to remove from */
    uint32_t capacity; /* capacity of the ring */
    volatile struct descriptor *descr; /* buffer descriptor array */
} hw_ring_t;

hw_ring_t rx;
hw_ring_t tx;

net_queue_handle_t rx_queue;
net_queue_handle_t tx_queue;

volatile struct eth_mac_regs *eth_mac;
volatile struct eth_dma_regs *eth_dma;

static inline bool hw_ring_full(hw_ring_t *ring)
{
    return ring->tail - ring->head == ring->capacity;
}

static inline bool hw_ring_empty(hw_ring_t *ring)
{
    return ring->tail - ring->head == 0;
}

static void update_ring_slot(hw_ring_t *ring, unsigned int idx, uint32_t status,
                             uint32_t cntl, uint32_t phys, uint32_t next)
{
    volatile struct descriptor *d = &(ring->descr[idx]);
    d->addr = phys;
    d->next = next;
    d->cntl = cntl;
    /* Ensure all writes to the descriptor are ordered before we set the flags
     * that makes hardware aware of this slot.
     */
    wwmb();
    d->status = status;
}

static void rx_provide()
{
    bool reprocess = true;
    while (reprocess) {
        while (!hw_ring_full(&rx) && !net_queue_empty_free(&rx_queue)) {
            net_buff_desc_t buffer;
            int err = net_dequeue_free(&rx_queue, &buffer);
            assert(!err);

            uint32_t idx = rx.tail % rx.capacity;
            uint32_t cntl = (MAX_RX_FRAME_SZ << DESC_RXCTRL_SIZE1SHFT) & DESC_RXCTRL_SIZE1MASK;
            if (idx + 1 == rx.capacity) {
                cntl |= DESC_RXCTRL_RXRINGEND;
            }

            update_ring_slot(&rx, idx, DESC_RXSTS_OWNBYDMA, cntl, buffer.io_or_offset, 0);
            rx.tail++;
        }

        net_request_signal_free(&rx_queue);
        reprocess = false;

        if (!net_queue_empty_free(&rx_queue) && !hw_ring_full(&rx)) {
            net_cancel_signal_free(&rx_queue);
            reprocess = true;
        }
    }

    /*
     * The following barrier orders the write to the DMA register to be after
     * the writes to the 'status' fields of the descriptors updated in function
     * update_ring_slot().
     */
    wwmb();

    eth_dma->rxpolldemand = POLL_DATA;
}

static void rx_return(void)
{
    bool packets_transferred = false;
    bool error = false;
    while (!hw_ring_empty(&rx)) {
        /* If buffer slot is still empty, we have processed all packets the device has filled */
        uint32_t idx = rx.head % rx.capacity;
        volatile struct descriptor *d = &(rx.descr[idx]);
        if (d->status & DESC_RXSTS_OWNBYDMA) {
            break;
        }

        /*
         * The following barrier orders the following reads from the descriptor to be after
         * the read from the 'status' field of the descriptor.
         */
        rrmb();

        if (d->status & DESC_RXSTS_ERROR) {
            sddf_dprintf("ETH|ERROR: RX descriptor returned with error status %x\n", d->status);
            idx = rx.tail % rx.capacity;
            uint32_t cntl = (MAX_RX_FRAME_SZ << DESC_RXCTRL_SIZE1SHFT) & DESC_RXCTRL_SIZE1MASK;
            if (idx + 1 == rx.capacity) {
                cntl |= DESC_RXCTRL_RXRINGEND;
            }

            update_ring_slot(&rx, idx, DESC_RXSTS_OWNBYDMA, cntl, d->addr, 0);
            rx.tail++;
            error = true;
        } else {
            net_buff_desc_t buffer = { d->addr, (d->status & DESC_RXSTS_LENMSK) >> DESC_RXSTS_LENSHFT };
            int err = net_enqueue_active(&rx_queue, buffer);
            assert(!err);
            packets_transferred = true;
        }
        rx.head++;
    }

    if (packets_transferred && net_require_signal_active(&rx_queue)) {
        net_cancel_signal_active(&rx_queue);
        sddf_notify(config.virt_rx.id);
    }

    if (error) {

        /*
        * The following barrier orders the write to the DMA register to be after
        * the writes to the 'status' fields of the descriptors updated in function
        * update_ring_slot().
        */
        wwmb();

        eth_dma->rxpolldemand = POLL_DATA;
    }
}

static void tx_provide(void)
{
    bool reprocess = true;
    while (reprocess) {
        while (!(hw_ring_full(&tx)) && !net_queue_empty_active(&tx_queue)) {
            net_buff_desc_t buffer;
            int err = net_dequeue_active(&tx_queue, &buffer);
            assert(!err);

            uint32_t idx = tx.tail % tx.capacity;
            uint32_t cntl = (((uint32_t) buffer.len) << DESC_TXCTRL_SIZE1SHFT) & DESC_TXCTRL_SIZE1MASK;
            cntl |= DESC_TXCTRL_TXLAST | DESC_TXCTRL_TXFIRST | DESC_TXCTRL_TXINT;
            if (idx + 1 == tx.capacity) {
                cntl |= DESC_TXCTRL_TXRINGEND;
            }
#if defined(CONFIG_PLAT_ODROIDC4) || defined(CONFIG_PLAT_ODROIDC2)
            cntl |= DESC_TXCTRL_TXCIC;
#endif
            update_ring_slot(&tx, idx, DESC_TXSTS_OWNBYDMA, cntl, buffer.io_or_offset, 0);

            tx.tail++;
        }

        net_request_signal_active(&tx_queue);
        reprocess = false;

        if (!hw_ring_full(&tx) && !net_queue_empty_active(&tx_queue)) {
            net_cancel_signal_active(&tx_queue);
            reprocess = true;
        }
    }

    /* The following barrier orders the write to the DMA register to be after the write to
     * the 'status' fields of the descriptors updated in function update_ring_slot().
     */
    wwmb();

    eth_dma->txpolldemand = POLL_DATA;
}

static void tx_return(void)
{
    bool enqueued = false;
    while (!hw_ring_empty(&tx)) {
        /* Ensure that this buffer has been sent by the device */
        uint32_t idx = tx.head % tx.capacity;
        volatile struct descriptor *d = &(tx.descr[idx]);
        if (d->status & DESC_TXSTS_OWNBYDMA) {
            break;
        }

        /*
         * The following barrier orders the following reads to the descriptor to be after
         * the read to the 'status' field of the descriptor.
         */
        rrmb();

        net_buff_desc_t buffer = { d->addr, 0 };
        int err = net_enqueue_free(&tx_queue, buffer);
        assert(!err);
        enqueued = true;
        tx.head++;
    }

    if (enqueued && net_require_signal_free(&tx_queue)) {
        net_cancel_signal_free(&tx_queue);
        sddf_notify(config.virt_tx.id);
    }
}

static void handle_irq()
{
    uint32_t e = eth_dma->status;
    eth_dma->status &= e;

    while (e & DMA_INTR_MASK) {
        if (e & DMA_INTR_TXF) {
            tx_return();
            tx_provide();
        }
        if (e & DMA_INTR_RXF) {
            rx_return();
        }
        if (e & DMA_INTR_ABNORMAL) {
            if (e & DMA_INTR_FBE) {
                sddf_dprintf("ETH|ERROR: Ethernet device fatal bus error %u\n", e);
            }
        }
        e = eth_dma->status;
        eth_dma->status &= e;
    }
}

static void eth_setup(void)
{
    eth_mac = device_resources.regions[0].region.vaddr;
    eth_dma = (void *)((uintptr_t)eth_mac + DMA_REG_OFFSET);
    uint32_t l = eth_mac->macaddr0lo;
    uint32_t h = eth_mac->macaddr0hi;

    rx.descr = (volatile struct descriptor *)device_resources.regions[1].region.vaddr;
    tx.descr = (volatile struct descriptor *)device_resources.regions[2].region.vaddr;
    rx.capacity = RX_COUNT;
    tx.capacity = TX_COUNT;

    /* Perform reset */
    eth_dma->busmode |= DMAMAC_SWRST;
    while (eth_dma->busmode & DMAMAC_SWRST);

    /* Perform flush */
    eth_dma->opmode = FLUSHTXFIFO;
    while (eth_dma->opmode & FLUSHTXFIFO);

    /* Reset removes the mac address */
    eth_mac->macaddr0lo = l;
    eth_mac->macaddr0hi = h;

#if defined(CONFIG_PLAT_ODROIDC4) || defined(CONFIG_PLAT_ODROIDC2) || defined(CONFIG_PLAT_ROCKPRO64)
    /*
     * Odroid-C4 uses the S905X3 SoC, whose ethernet MAC has a 4KB RX FIFO and a 2KB TX FIFO
     * and uses a 32-bit AHB bus. Odroid-C2 and rockpro64 have the same hardware configuration.
     * We use the maximum allowed TxPBL value here (128 = 16 * 8),
     * in which [2048 - (128 + 3) * (32 / 8) = 1524 > packet size] to avoid dead-lock.
     * The RxPBL value here is also the maximum value (256 = 32 * 8).
     */
    eth_dma->busmode = PRIORXTX_11 | DMA_PBL_X | USE_SEP_PBL | ((32 << RX_PBL_SHFT) & RX_PBL_MASK)
                     | ((16 << TX_PBL_SHFT) & TX_PBL_MASK);
#endif
    /*
     * Operate in store-and-forward mode.
     * Continue DMA on 2nd frame while updating status on first
     */
    eth_dma->opmode = RX_STOREFORWARD | TX_STOREFORWARD | TX_OPSCND;
    eth_mac->conf = FULLDPLXMODE | IP_CHK_OFFLD;

    eth_dma->rxdesclistaddr = device_resources.regions[1].io_addr;
    eth_dma->txdesclistaddr = device_resources.regions[2].io_addr;

    eth_mac->framefilt |= PMSCUOUS_MODE;
}

void init(void)
{
    assert(net_config_check_magic(&config));
    assert(device_resources_check_magic(&device_resources));
    assert(device_resources.num_irqs == 1);
    assert(device_resources.num_regions == 3);

    // All buffers should fit within our DMA region
    assert(RX_COUNT * sizeof(struct descriptor) <= device_resources.regions[1].region.size);
    assert(TX_COUNT * sizeof(struct descriptor) <= device_resources.regions[2].region.size);

    // IO address of all descriptors must be 32-bit
    uintptr_t rx_first_desc_io_addr = device_resources.regions[1].io_addr;
    uintptr_t rx_last_desc_io_addr = rx_first_desc_io_addr + RX_COUNT * sizeof(struct descriptor) - 1;
    assert(rx_first_desc_io_addr < UINT32_MAX);
    assert(rx_last_desc_io_addr <= UINT32_MAX);
    uintptr_t tx_first_desc_io_addr = device_resources.regions[2].io_addr;
    uintptr_t tx_last_desc_io_addr = tx_first_desc_io_addr + TX_COUNT * sizeof(struct descriptor) - 1;
    assert(tx_first_desc_io_addr < UINT32_MAX);
    assert(tx_last_desc_io_addr <= UINT32_MAX);

    eth_setup();

    net_queue_init(&rx_queue, config.virt_rx.free_queue.vaddr, config.virt_rx.active_queue.vaddr,
                   config.virt_rx.num_buffers);
    net_queue_init(&tx_queue, config.virt_tx.free_queue.vaddr, config.virt_tx.active_queue.vaddr,
                   config.virt_tx.num_buffers);

    rx_provide();
    tx_provide();

    /* Enable IRQs */
    eth_dma->intenable |= DMA_INTR_MASK;

    /* Disable uneeded GMAC irqs */
    eth_mac->intmask |= GMAC_INTR_MASK;

    /* We are ready to receive. Enable. */
    eth_mac->conf |= RX_ENABLE | TX_ENABLE;
    eth_dma->opmode |= TXSTART | RXSTART;
}

void notified(sddf_channel ch)
{
    if (ch == device_resources.irqs[0].id) {
        handle_irq();
        sddf_deferred_irq_ack(ch);
    } else if (ch == config.virt_rx.id) {
        rx_provide();
    } else if (ch == config.virt_tx.id) {
        tx_provide();
    } else {
        sddf_dprintf("ETH|LOG: received notification on unexpected channel %u\n", ch);
    }
}
