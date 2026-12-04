# Copyright 2026, UNSW
# SPDX-License-Identifier: BSD-2-Clause
import argparse
import os
import shutil
import sys
from typing import Optional

from acacia import (
    DeviceTreeBlob,
    Map,
    MemoryRegion,
    ProtectionDomain,
    SchedulingProperties,
    System,
    x86_64,
)
from acacia.irq import IrqIoapic
from acacia.x86 import IOPort

sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../"))
from acacia_sddf import BOARDS, sDDFEthernet, sDDFLWIP, sDDFSerial, sDDFTimer


def generate(
    sdf_file: str,
    output_dir: str,
):
    timer = sDDFTimer(sdf, board.timer.compatible, board.timer.node_path)
    serial = sDDFSerial(
        sdf,
        board.serial.compatible,
        board.serial.node_path,
        driver_prio=201,
        virt_tx_prio=200,
        allow_rx=False,
        enable_color=True,
        baud_rate=board.baud_rate if board.baud_rate else 115200,
    )

    vswitch = ProtectionDomain(
        sdf,
        "net_vswitch",
        "network_vswitch.elf",
        scheduling=SchedulingProperties(priority=97),
    )
    ethernet = sDDFEthernet(
        sdf,
        board.ethernet.compatible,
        board.ethernet.node_path,
        driver_prio=101,
        virt_tx_prio=100,
        virt_rx_prio=99,
        vswitch=vswitch,
    )

    if board.name == "star64":
        # For ethernet reset, the Pine64 Star64 driver needs access to the
        # clock controller. We do not have a clock driver for this platform so the
        # ethernet driver does it directly.
        clock_controller = MemoryRegion(
            sdf, "clock_controller", 0x10_000, paddr=0x17000000, cached=False
        )
        ethernet.driver.add_map(Map(clock_controller, 0x3000000, "rw"))
    elif board.name == "rpi4b_1gb":
        # Ethernet driver requires timer access to wait for reconfiguration
        timer.add_client(ethernet.driver)

        mbox = MemoryRegion(sdf, "mbox", 0x10_000, paddr=0xFE00B000, cached=False)
        ethernet.driver.add_map(Map(mbox, 0x3000000, "rw"))

    if board.arch == x86_64:
        hw_net_rings = MemoryRegion(
            sdf, "hw_net_rings", 65536, paddr=0x7A000000, cached=False
        )
        ethernet.driver.add_map(Map(hw_net_rings, 0x7000_0000, "rw"))

        virtio_net_regs = MemoryRegion(
            sdf, "virtio_net_regs", 0x4000, paddr=0xFE000000, cached=False
        )
        virtio_net_regs_map = Map(virtio_net_regs, 0x6000_0000, "rw")
        ethernet.driver.add_map(virtio_net_regs_map)

        virtio_net_irq = IrqIoapic(ioapic_id=0, pin=11, vector=1, id=16)
        ethernet.driver.add_irq(virtio_net_irq)

        pci_config_address_port = IOPort(0xCF8, 4, 1)
        ethernet.driver.add_ioport(pci_config_address_port)

        pci_config_data_port = IOPort(0xCFC, 4, 2)
        ethernet.driver.add_ioport(pci_config_data_port)

    client0 = ProtectionDomain(
        sdf,
        "client0",
        "client.elf",
        scheduling=SchedulingProperties(priority=96, budget=20000),
    )

    client1 = ProtectionDomain(
        sdf,
        "client1",
        "client.elf",
        scheduling=SchedulingProperties(priority=96, budget=20000),
    )

    client2 = ProtectionDomain(
        sdf,
        "client2",
        "client.elf",
        scheduling=SchedulingProperties(priority=96, budget=20000),
    )

    client3 = ProtectionDomain(
        sdf,
        "client3",
        "client.elf",
        scheduling=SchedulingProperties(priority=96, budget=20000),
    )

    for c in (client0, client1, client2, client3):
        serial.add_client(c)
        timer.add_client(c)
        copier = ProtectionDomain(
            sdf,
            f"{c.name}_net_copier",
            "network_copy.elf",
            scheduling=SchedulingProperties(priority=98, budget=20000),
        )
        ethernet.add_client(c, copier=copier, vswitch_client=True)

        # add LWIPs. Don't need to store subsystem object, it registers with Acacia at init
        sDDFLWIP(ethernet, c)

    # ACLs
    # 0 -> 1, 2, 3, V
    # 1 -> 0, 2, V
    # 2 -> 0, 1, V
    # 3 -> 0, V
    ethernet.add_acl_rule(client0, client1, True, True)
    ethernet.add_acl_rule(client0, client2, True, True)
    ethernet.add_acl_rule(client0, client3, True, True)
    ethernet.add_acl_rule(client0, ethernet.virt_tx, True, True)
    ethernet.add_acl_rule(client1, client2, True, True)
    ethernet.add_acl_rule(client1, ethernet.virt_tx, True, True)
    ethernet.add_acl_rule(client2, ethernet.virt_tx, True, True)
    ethernet.add_acl_rule(client3, ethernet.virt_tx, True, True)

    sdf.write_xml_and_config(f"{output_dir}/{sdf_file}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--dtb", required=False)
    parser.add_argument("--sddf", required=True)
    parser.add_argument("--board", required=True, choices=[b.name for b in BOARDS])
    parser.add_argument("--output", required=True)
    parser.add_argument("--sdf", required=True)

    args = parser.parse_args()

    board = next(filter(lambda b: b.name == args.board, BOARDS))

    if board.arch != x86_64:
        dtb = DeviceTreeBlob(args.dtb)
    else:
        dtb = None
    sdf = System(board.arch, board.paddr_top, dtb)

    generate(args.sdf, args.output)
