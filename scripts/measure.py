#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Measures a start of a distribution: the instructions and the accesses of device registers until
its boot loader starts and until boot services end, and how full the firmware's tables get."""

import collections
import pathlib
import re
import struct
import subprocess
import sys
import tempfile
import time

from distributions import PATIENCE, RELEASES, fetch
from rust_tools import firmware
from test_firmware import BOARD, QEMU_TREE

BASE = 0x4400_0000
# Starts performance counter 0, which counts instructions, and jumps to the firmware.
STARTER = [
    0xD2800109, 0xD51BEC09,  # mov x9, #8; msr pmevtyper0_el0, x9, "instruction executed"
    0xD2800029, 0xD51B9C29,  # mov x9, #1; msr pmcntenset_el0, x9
    0xD51B9C09, 0xD5033FDF,  # msr pmcr_el0, x9; isb
    0x58000080, 0x580000A1, 0x580000C4, 0xD61F0080,  # ldr x0, 1f; ldr x1, 2f; ldr x4, 3f; br x4
]
# What the firmware prints at the two ends that are measured.
ENDS = ["until the first program starts", "until boot services have ended"]
# Devices by the names that QEMU gives their registers.
DEVICES = {"virtio-mmio": "virtio", "gic_dist": "interrupts", "gic_cpu": "interrupts",
           "pl011": "debug console", "pl031": "clock"}
CONSOLE = "pl011"


def accesses(trace):
    """The accesses of each kind of device until each end, from QEMU's own account of them. What the
    firmware prints is part of it, one character with each write to the console."""
    line = re.compile(r"memory_region_ops_(read|write) .* addr (0x[0-9a-f]+) value (0x[0-9a-f]+) .* name '(.*)'")
    count, printed, ends = collections.Counter(), "", list(ENDS)
    with trace.open() as lines:
        for text in lines:
            found = line.search(text)
            if not found:
                raise ValueError(f"not an access: {text}")
            what, address, value, name = found.groups()
            kind = DEVICES.get(name, name)
            count[kind] += 1
            if kind == "virtio" and what == "write" and int(address, 16) & 0x1FF == 0x50:
                count["of them QueueNotify"] += 1
            if name == CONSOLE and what == "write" and int(address, 16) & 0xFFF == 0:
                printed = (printed + chr(int(value, 16) & 255))[-80:]
                if printed.endswith(ends[0]):
                    yield count.copy()
                    ends.pop(0)
                    if not ends:
                        return
    raise ValueError(f"the start did not come so far: {ends}")


def measure(image, disk):
    """Starts a disk, and gives what the firmware printed and the accesses until both ends."""
    with tempfile.TemporaryDirectory() as directory:
        here = pathlib.Path(directory)
        (here / "starter").write_bytes(struct.pack("<10I3Q", *STARTER, QEMU_TREE, 0, BASE))
        board = [f"file:{here}/serial" if word == "stdio" else word for word in BOARD]
        machine = subprocess.Popen([
            # Without this, QEMU has a way past its own account for `QueueNotify`.
            *board, "-global", "virtio-mmio.ioeventfd=off", "-icount", "shift=0", "-kernel", str(here / "starter"),
            "-device", f"loader,file={image},addr={BASE:#x},force-raw=on",
            "-chardev", f"file,id=c,path={here}/console", "-device", "virtio-serial-device",
            "-device", "virtconsole,chardev=c", "-device", "virtio-rng-device",
            "-drive", f"if=none,id=d,file={disk},format=qcow2,snapshot=on",
            "-device", "virtio-blk-device,drive=d", "-trace", "memory_region_ops_*",
            "-D", str(here / "trace")], stdin=subprocess.DEVNULL)
        began, said = time.monotonic(), ""
        try:
            while ENDS[1] not in said:
                if machine.poll() is not None or time.monotonic() - began > PATIENCE:
                    raise ValueError(f"boot services did not end:\n{said}")
                time.sleep(0.2)
                said = (here / "serial").read_text(errors="replace") if (here / "serial").exists() else ""
        finally:
            machine.terminate()
            machine.wait()
        return said, list(accesses(here / "trace"))


def main():
    words = sys.argv[1:]
    listed = [r for r in RELEASES if not words or any(word in r.name for word in words)]
    _, image = firmware("counted")
    for release in listed:
        said, counted = measure(image, fetch(release))
        print(release.name)
        for end, count in zip(ENDS, counted):
            instructions = re.search(rf"(\d+) instructions {end}(.*)", said)
            print(f"  {end}: {int(instructions[1]):,} instructions{instructions[2]}, "
                  f"{count.total() - count['of them QueueNotify']} accesses, {dict(count)}")
        print("  " + re.search("boot services end, .*", said)[0])
    return 0 if listed else 1


if __name__ == "__main__":
    sys.exit(main())
