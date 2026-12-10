# Copyright 2025, UNSW
# SPDX-License-Identifier: BSD-2-Clause
import argparse
import os
import sys

from acacia import DeviceTreeBlob, ProtectionDomain, System, MemoryRegion, Map
from acacia.arch import x86_64

sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../.."))
from acacia_sddf import BOARDS, sDDFTimer, Board


def generate(board: Board, sdf_file: str, output_dir: str):
    client = ProtectionDomain(sdf, "client", "client.elf", priority=1)

    timer = sDDFTimer(sdf, board.timer.compatible, board.timer.node_path)
    timer.add_client(client)

    if board.name == "firefly_aibox_k3":
        # U-Boot on this board does not set up the clk to the timer block, so we need to do it
        # ourselves, see inside the driver's init() function for more specifics.
        apb_ctrl_mr = MemoryRegion(sdf, "apb_controller_mr", 0x1000, paddr=0xd4015000, cached=False)
        timer.driver.add_map(Map(apb_ctrl_mr, 0x3000000, "rw", setvar_vaddr="apb_ctrl"))

    sdf.make_config_structs()
    out_file = f"{output_dir}/{sdf_file}"
    sdf.write_xml_file(out_file)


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

    generate(board, args.sdf, args.output)
