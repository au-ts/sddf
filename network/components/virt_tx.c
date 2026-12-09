/*
 * Copyright 2024, UNSW
 * SPDX-License-Identifier: BSD-2-Clause
 */

#include <os/sddf.h>
#include <sddf/network/queue.h>
#include <sddf/network/config.h>
#include <sddf/util/cache.h>
#include <sddf/util/util.h>
#include <sddf/util/printf.h>

__attribute__((__section__(".net_virt_tx_config"))) net_virt_tx_config_t config;

typedef struct state {
    net_queue_handle_t tx_queue_drv;
    net_queue_handle_t tx_queue_clients[SDDF_NET_MAX_CLIENTS];
} state_t;

state_t state;

bool extract_offset(uintptr_t *phys, uint8_t *client, uint8_t *oid)
{
    for (uint8_t c = 0; c < config.num_clients; c++) {
        for (uint8_t i = 0; i < config.clients[c].num_regions; i++) {
            if (*phys >= config.clients[c].regions[i].data.io_addr
                && *phys < config.clients[c].regions[i].data.io_addr
                               + config.clients[c].regions[i].num_buffers * NET_BUFFER_SIZE) {
                *phys = *phys - config.clients[c].regions[i].data.io_addr;
                *client = c;
                *oid = i;
                return true;
            }
        }
    }
    return false;
}

void tx_provide(void)
{
    bool enqueued = false;
    for (int client = 0; client < config.num_clients; client++) {
        bool reprocess = true;
        while (reprocess) {
            while (!net_queue_empty_active(&state.tx_queue_clients[client])) {
                net_buff_desc_t buffer;
                int err = net_dequeue_active(&state.tx_queue_clients[client], &buffer);
                assert(!err);

                if (buffer.len == 0 || buffer.len > NET_BUFFER_SIZE) {
                    sddf_dprintf(
                        "VIRT_TX|LOG: Client provided buffer with len == 0 or > buffer size, buffer.len == %u\n",
                        buffer.len);
                    err = net_enqueue_free(&state.tx_queue_clients[client], buffer);
                    assert(!err);
                    continue;
                }

                if (buffer.oid >= config.clients[client].num_regions) {
                    sddf_dprintf(
                        "VIRT_TX|LOG: Client provided buffer with id %d which is not from within the mapped memory\n",
                        buffer.oid);
                    err = net_enqueue_free(&state.tx_queue_clients[client], buffer);
                    assert(!err);
                    continue;
                }

                if (buffer.io_or_offset % NET_BUFFER_SIZE
                    || buffer.io_or_offset
                           >= NET_BUFFER_SIZE * config.clients[client].regions[buffer.oid].num_buffers) {
                    sddf_dprintf("VIRT_TX|LOG: Client provided offset %lx which is not buffer aligned or outside of buffer region\n",
                                 buffer.io_or_offset);
                    err = net_enqueue_free(&state.tx_queue_clients[client], buffer);
                    assert(!err);
                    continue;
                }

#if defined(CONFIG_PLAT_HIFIVE_P550)
                // flush by physical address on P550
                uintptr_t buffer_addr = buffer.io_or_offset
                                       + (uintptr_t)config.clients[client].regions[buffer.oid].data.io_addr;
#else
                uintptr_t buffer_addr = buffer.io_or_offset
                                       + (uintptr_t)config.clients[client].regions[buffer.oid].data.region.vaddr;
#endif
                cache_clean(buffer_addr, buffer_addr + buffer.len);

                buffer.io_or_offset = buffer.io_or_offset + config.clients[client].regions[buffer.oid].data.io_addr;
                err = net_enqueue_active(&state.tx_queue_drv, buffer);
                assert(!err);
                enqueued = true;
            }

            net_request_signal_active(&state.tx_queue_clients[client]);
            reprocess = false;

            if (!net_queue_empty_active(&state.tx_queue_clients[client])) {
                net_cancel_signal_active(&state.tx_queue_clients[client]);
                reprocess = true;
            }
        }
    }

    if (enqueued && net_require_signal_active(&state.tx_queue_drv)) {
        net_cancel_signal_active(&state.tx_queue_drv);
        sddf_deferred_notify(config.driver.id);
    }
}

void tx_return(void)
{
    bool reprocess = true;
    bool notify_clients[SDDF_NET_MAX_CLIENTS] = { false };
    while (reprocess) {
        while (!net_queue_empty_free(&state.tx_queue_drv)) {
            net_buff_desc_t buffer;
            int err = net_dequeue_free(&state.tx_queue_drv, &buffer);
            assert(!err);

            uint8_t oid = 0, client = 0;
            bool success = extract_offset(&buffer.io_or_offset, &client, &oid);
            assert(success);
            buffer.oid = oid;

            err = net_enqueue_free(&state.tx_queue_clients[client], buffer);
            assert(!err);
            notify_clients[client] = true;
        }

        net_request_signal_free(&state.tx_queue_drv);
        reprocess = false;

        if (!net_queue_empty_free(&state.tx_queue_drv)) {
            net_cancel_signal_free(&state.tx_queue_drv);
            reprocess = true;
        }
    }

    for (int client = 0; client < config.num_clients; client++) {
        if (notify_clients[client] && net_require_signal_free(&state.tx_queue_clients[client])) {
            net_cancel_signal_free(&state.tx_queue_clients[client]);
            sddf_notify(config.clients[client].conn.id);
        }
    }
}

void notified(sddf_channel ch)
{
    tx_return();
    tx_provide();
}

void init(void)
{
    assert(net_config_check_magic(&config));

    /* Set up driver queues */
    net_queue_init(&state.tx_queue_drv, config.driver.free_queue.vaddr, config.driver.active_queue.vaddr,
                   config.driver.num_buffers);

    for (int i = 0; i < config.num_clients; i++) {
        net_queue_init(&state.tx_queue_clients[i], config.clients[i].conn.free_queue.vaddr,
                       config.clients[i].conn.active_queue.vaddr, config.clients[i].conn.num_buffers);
    }

    tx_provide();
}
