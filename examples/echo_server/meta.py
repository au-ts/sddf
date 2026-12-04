# Copyright 2025, UNSW
# SPDX-License-Identifier: BSD-2-Clause
import argparse
import json
import os
import sys
from typing import Callable, List, Optional

from acacia import (
    Channel,
    ConfigStruct,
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
from acacia_sddf import BOARDS, sDDFEthernet, sDDFSerial, sDDFTimer, sDDFLWIP


def generate(
    sdf_file: str,
    output_dir: str,
    dtb: Optional[DeviceTreeBlob],
    get_core: Callable[[str], int],
    pmu_event_ids: List[int],
):

    timer = sDDFTimer(
        sdf, board.timer.compatible, board.timer.node_path, cpu=get_core("timer_driver")
    )
    serial = sDDFSerial(
        sdf,
        board.serial.compatible,
        board.serial.node_path,
        cpu=get_core("serial_driver"),
        driver_prio=201,
        virt_tx_prio=200,
        allow_rx=False,
        enable_color=True,
        baud_rate=board.baud_rate if board.baud_rate else 115200,
    )

    ethernet = sDDFEthernet(
        sdf,
        board.ethernet.compatible,
        board.ethernet.node_path,
        driver_prio=101,
        virt_tx_prio=100,
        virt_rx_prio=99,
        cpu=get_core("ethernet_driver"),  # Assign everything to driver prio initially
    )

    # Reassign components to whatever CPU is specified for benchmark
    for pd, core in (
        (ethernet.virt_rx, get_core("net_virt_rx")),
        (ethernet.virt_tx, get_core("net_virt_tx")),
    ):
        pd.cpu = core

    if board.name == "star64":
        # For ethernet reset, the Pine64 Star64 driver needs access to the
        # clock controller. We do not have a clock driver for this platform so the
        # ethernet driver does it directly.
        clock_controller = MemoryRegion(
            sdf, "clock_controller", 0x10_000, paddr=0x17000000, cached=False
        )
        ethernet.driver.add_map(Map(clock_controller, 0x3000000, "rw"))
    elif board.name == "rock3b":
        # For ethernet reset, we need to disable areset_gmac0 which is left high by u-boot
        clock_controller = MemoryRegion(
            sdf, "clock_controller", 0x10_000, paddr=0xFDD20000, cached=False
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
        "echo.elf",
        scheduling=SchedulingProperties(priority=97, budget=20000),
        cpu=get_core("client0"),
    )
    client1 = ProtectionDomain(
        sdf,
        "client1",
        "echo.elf",
        scheduling=SchedulingProperties(priority=97, budget=20000),
        cpu=get_core("client1"),
    )

    client0_net_copier = ProtectionDomain(
        sdf,
        "client0_net_copier",
        "network_copy.elf",
        scheduling=SchedulingProperties(priority=98, budget=20000),
        cpu=get_core("client0_net_copier"),
    )
    client1_net_copier = ProtectionDomain(
        sdf,
        "client1_net_copier",
        "network_copy.elf",
        scheduling=SchedulingProperties(priority=98, budget=20000),
        cpu=get_core("client1_net_copier"),
    )
    for client, copier in (
        (client0, client0_net_copier),
        (client1, client1_net_copier),
    ):
        serial.add_client(client)
        timer.add_client(client)
        ethernet.add_client(client, copier=copier)
        # add LWIPs. Don't need to store subsystem object, it registers with Acacia at init
        sDDFLWIP(ethernet, client)

    # Sort pds into cores, ensure all PDs have a core allocation
    pds_per_core = {}
    for pd in sdf.pds:
        try:
            core = get_core(pd.name)
        except Exception:
            raise ValueError(
                f"PD {pd.name} is missing from your core allocation configuration file!"
            )
        if core in pds_per_core:
            pds_per_core[core].append(pd)
        else:
            pds_per_core[core] = [pd]
    num_cores = len(pds_per_core)

    # Allocate benchmarking resources
    core_objs = [{} for _ in range(num_cores)]
    for i in range(num_cores):
        core = sorted(pds_per_core)[i]
        core_objs[i]["core"] = core

        # Create benchmark and idle PDs for each active core
        core_objs[i]["idle"] = ProtectionDomain(
            sdf,
            f"bench_idle{core}",
            "idle.elf",
            priority=1,
            cpu=core,
        )

        core_objs[i]["bench"] = ProtectionDomain(
            sdf, f"bench{core}", "benchmark.elf", priority=254, cpu=core
        )

        # Benchmark PD requires serial output
        serial.add_client(core_objs[i]["bench"], override_prio_check=True)

        # Create formatted list of children for benchmark PD
        core_objs[i]["children"] = []
        for pd in pds_per_core[core]:
            child_id = core_objs[i]["bench"].add_child_pd(pd)
            core_objs[i]["children"].append(
                ConfigStruct(
                    fields={
                        "name": pd.name,
                        "child_id": child_id,
                    },
                    type_name="benchmark_child_config_t",
                )
            )

        # Create benchmark to idle init channel
        core_objs[i]["init_ch"] = Channel(
            sdf,
            Channel.End(core_objs[i]["idle"]),
            Channel.End(core_objs[i]["bench"]),
        )

        # Create benchmarking start and stop channels
        if i == 0:
            # First active core is notified by benchmarking client
            core_objs[i]["start_ch"] = Channel(
                sdf,
                Channel.End(client0, can_notify=True),
                Channel.End(core_objs[i]["bench"], can_notify=True),
            )
            core_objs[i]["stop_ch"] = Channel(
                sdf,
                Channel.End(client0, can_notify=True),
                Channel.End(core_objs[i]["bench"], can_notify=True),
            )
        else:
            # Other cores are notified by benchmark PD on previous core
            core_objs[i]["start_ch"] = Channel(
                sdf,
                Channel.End(core_objs[i - 1]["bench"], can_notify=True),
                Channel.End(core_objs[i]["bench"], can_notify=True),
            )
            core_objs[i]["stop_ch"] = Channel(
                sdf,
                Channel.End(core_objs[i - 1]["bench"], can_notify=True),
                Channel.End(core_objs[i]["bench"], can_notify=True),
            )

        # Add cycle counter memory region for idle to share counts with benchmarking client
        cycle_counters_mr = MemoryRegion(sdf, f"cycle_counters{core}", 0x1000)
        core_objs[i]["idle"].add_map(Map(cycle_counters_mr, 0x5_000_000, "rw"))
        client0.add_map(Map(cycle_counters_mr, 0x20_000_000 + 0x1000 * i, "r"))

        # Create configuration structures to be serialised
        sdf.add_freestanding_config_struct(
            ConfigStruct(
                fields={
                    "cycle_counters": 0x5_000_000,
                    "init_channel": core_objs[i]["init_ch"].id_for_pd(
                        core_objs[i]["idle"]
                    ),
                },
                type_name="benchmark_idle_config_t",
                section_name="benchmark_config",
                pd=core_objs[i]["idle"],
            )
        )

        if i == 0:
            # We first create a config for the benchmarking client
            sdf.add_freestanding_config_struct(
                ConfigStruct(
                    fields={
                        "start_ch": core_objs[i]["start_ch"].id_for_pd(client0),
                        "stop_ch": core_objs[i]["stop_ch"].id_for_pd(client0),
                        "num_cores": num_cores,
                        "core_ccounts": list(
                            ((0x20_000_000 + 0x1000 * i) for i in range(num_cores))
                        ),
                    },
                    type_name="benchmark_client_config_t",
                    section_name="benchmark_client_config",
                    pd=client0,
                )
            )
        else:
            # Then we create the config for the benchmark PD on the previous core
            sdf.add_freestanding_config_struct(
                ConfigStruct(
                    fields={
                        "rx_start_ch": core_objs[i - 1]["start_ch"].id_for_pd(
                            core_objs[i - 1]["bench"]
                        ),
                        "tx_start_ch": core_objs[i]["start_ch"].id_for_pd(
                            core_objs[i - 1]["bench"]
                        ),
                        "rx_stop_ch": core_objs[i - 1]["stop_ch"].id_for_pd(
                            core_objs[i - 1]["bench"]
                        ),
                        "tx_stop_ch": core_objs[i]["stop_ch"].id_for_pd(
                            core_objs[i - 1]["bench"]
                        ),
                        "init_ch": core_objs[i - 1]["init_ch"].id_for_pd(
                            core_objs[i - 1]["bench"]
                        ),
                        "core": core_objs[i - 1]["core"],
                        "last_core": False,
                        "num_children": len(core_objs[i - 1]["children"]),
                        "children": core_objs[i - 1]["children"],
                        "pmu_events": pmu_event_ids,
                        "num_pmu_events": len(pmu_event_ids),
                    },
                    type_name="benchmark_config_t",
                    section_name="benchmark_config",
                    pd=core_objs[i - 1]["bench"],
                )
            )

    # Finally create the last benchmark PD config
    sdf.add_freestanding_config_struct(
        ConfigStruct(
            fields={
                "rx_start_ch": core_objs[num_cores - 1]["start_ch"].id_for_pd(
                    core_objs[num_cores - 1]["bench"]
                ),
                "tx_start_ch": 0,
                "rx_stop_ch": core_objs[num_cores - 1]["stop_ch"].id_for_pd(
                    core_objs[num_cores - 1]["bench"]
                ),
                "tx_stop_ch": 0,
                "init_ch": core_objs[num_cores - 1]["init_ch"].id_for_pd(
                    core_objs[num_cores - 1]["bench"]
                ),
                "core": core_objs[num_cores - 1]["core"],
                "last_core": True,
                "num_children": len(core_objs[num_cores - 1]["children"]),
                "children": core_objs[num_cores - 1]["children"],
                "pmu_events": pmu_event_ids,
                "num_pmu_events": len(pmu_event_ids),
            },
            type_name="benchmark_config_t",
            section_name="benchmark_config",
            pd=core_objs[num_cores - 1]["bench"],
        )
    )

    out_file = f"{output_dir}/{sdf_file}"
    sdf.write_xml_and_config(out_file)


# ARM PMU event identifier dictionary:
#
# The pmu_event_table structure (defined in benchmark.c) lists the set of PMU
# events the system can be configured to track during a benchmark run. The
# python dictionary bench_pmu_events encodes this enum. For each enum event x:
#
# bench_pmu_events[x][0] = the enum value of x
# bench_pmu_events[x][1] = any ARM boards listed in BOARDS that DO NOT support
# benchmark tracking of event x
#
# Which PMU events are tracked can be configured by setting the make flag
# BENCH_PMU_EVENTS to a comma separated list of events.
#
# See the echo server README.md for more information, in particular if you wish
# to track a PMU event which is not currently listed.
bench_pmu_events = {
    "L1I_CACHE_MISS": (1, []),
    "L1I_TLB_MISS": (2, []),
    "L1D_CACHE_MISS": (3, []),
    "L1D_CACHE": (4, []),
    "L1D_TLB_MISS": (5, []),
    "LOAD_INSTRUCTIONS": (6, []),
    "STORE_INSTRUCTIONS": (7, []),
    "INSTRUCTIONS": (8, []),
    "BRANCH_MISPREDICT": (16, []),
    "CPU_CYCLES": (17, []),
    "MEM_ACCESS": (19, []),
    "CHAIN": (30, []),
    "STALL_FRONTEND_CACHE": (31, ["rpi4b_1gb"]),
    "STALL_FRONTEND_TLB": (32, ["rpi4b_1gb"]),
    "STALL_BACKEND_ILOCK": (33, ["rpi4b_1gb"]),
    "STALL_BACKEND_LD": (34, ["rpi4b_1gb"]),
    "STALL_BACKEND_ST": (35, ["rpi4b_1gb"]),
}

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--dtb", required=False)
    parser.add_argument("--sddf", required=True)
    parser.add_argument("--board", required=True, choices=[b.name for b in BOARDS])
    parser.add_argument("--output", required=True)
    parser.add_argument("--sdf", required=True)
    parser.add_argument("--smp", required=True)
    parser.add_argument("--bench_pmu_events", required=False)

    args = parser.parse_args()

    board = next(filter(lambda b: b.name == args.board, BOARDS))

    if board.arch != x86_64:
        dtb = DeviceTreeBlob(args.dtb)
    else:
        dtb = None
    sdf = System(board.arch, board.paddr_top, dtb)

    with open(args.smp, "r") as core_alloc:
        core_dict = json.load(core_alloc)
    get_core = lambda name: core_dict[name]

    if args.bench_pmu_events:
        pmu_events = args.bench_pmu_events.split(",")
    else:
        # If benchmarking PMU events are not provided, we use these default events
        pmu_events = [
            "INSTRUCTIONS",
            "CHAIN",
            "MEM_ACCESS",
            "CHAIN",
            "L1D_CACHE_MISS",
            "CHAIN",
        ]

    assert (
        len(pmu_events) <= 6
    ), "Supplied more than 6 benchmarking PMU events to track!"
    pmu_event_ids = []
    for i in range(len(pmu_events)):
        if not i % 2:
            assert (
                pmu_events[i] != "CHAIN"
            ), f"Chaining (overflow counting) can only be used by odd counters (selected counter {i})!"

        assert (
            pmu_events[i] in bench_pmu_events
        ), f"Selected PMU event {i} ({pmu_events[i]}) is not supported!"

        assert (
            args.board not in bench_pmu_events[pmu_events[i]][1]
        ), f"Selected PMU event {i} ({pmu_events[i]}) is not supported by board {args.board}!"

        pmu_event_ids.append(bench_pmu_events[pmu_events[i]][0])

    generate(args.sdf, args.output, dtb, get_core, pmu_event_ids)
