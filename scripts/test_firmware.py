#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Runs the firmware and the cores' test program on an emulated Cortex-A76."""

import pathlib
import re
import struct
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

from rust_tools import build, firmware

QEMU = ["qemu-system-aarch64", "-cpu", "cortex-a76", "-nographic", "-nodefaults"]
BOARD = [*QEMU, "-M", "virt,gic-version=2", "-m", "1G", "-serial", "stdio",
         "-global", "virtio-mmio.force-legacy=false"]
# The board's RAM, and where QEMU puts the device tree beside a kernel this small.
RAM = 0x4000_0000
END = RAM + (1 << 30)
QEMU_TREE = 0x4800_0000
# Where a test puts a tree of its own, and pages nothing uses.
OWN_TREE = 0x5000_0000
HIDDEN = 0x5400_0000
KEPT = 0x5800_0000
MEBIBYTE = 1 << 20


def tree(hidden, console=4096, ram=((RAM, END - RAM),)):
    """A device tree of the board's RAM, console and PSCI, with one `no-map` range and one that
    is only reserved. The console has this many bytes of registers."""
    names, structure = b"", b""

    def token(*parts):
        nonlocal structure
        for part in parts:
            part = struct.pack(">I", part) if isinstance(part, int) else part
            structure += part + bytes(-len(part) % 4)

    def node(name, properties, inner=lambda: None):
        nonlocal names
        token(1, name.encode() + b"\0")
        for key, value in properties.items():
            token(3, len(value), len(names), value)
            names += key.encode() + b"\0"
        inner()
        token(2)

    cells = {"#address-cells": struct.pack(">I", 2), "#size-cells": struct.pack(">I", 2)}

    def children():
        node("memory", {"device_type": b"memory\0", "reg": b"".join(struct.pack(">QQ", *r) for r in ram)})
        node("psci", {"compatible": b"arm,psci-1.0\0", "method": b"hvc\0"})
        node("uart", {"compatible": b"arm,pl011\0", "reg": struct.pack(">QQ", 0x900_0000, console)})
        node("reserved-memory", cells, lambda: (
            node("hidden", {"no-map": b"", "reg": struct.pack(">QQ", *hidden)}),
            node("kept", {"reg": struct.pack(">QQ", KEPT, 1)})))

    node("", cells, children)
    token(9)
    start = 40 + 16
    total = start + len(structure) + len(names)
    header = struct.pack(">10I", 0xd00dfeed, total, start, start + len(structure), 40, 17, 16, 0,
                         len(names), len(structure))
    return header + bytes(16) + structure + names


def boot(image, base=None, at=QEMU_TREE, own=None, asked=0):
    """Boots an image and returns what it printed. With a base, a stub jumps to it there, with
    the address of the tree in `x0` and what to ask for in `x1`."""
    with tempfile.TemporaryDirectory() as directory:
        here = pathlib.Path(directory)
        if base is None:
            more = ["-kernel", str(image)]
        else:
            # ldr x0, 1f; ldr x1, 2f; ldr x4, 3f; br x4; 1: 2: 3:
            code = [0x58000080, 0x580000a1, 0x580000c4, 0xd61f0080]
            (here / "stub").write_bytes(struct.pack("<4I3Q", *code, at, asked, base))
            more = ["-kernel", str(here / "stub"),
                    "-device", f"loader,file={image},addr={base:#x},force-raw=on"]
        if own is not None:
            (here / "tree").write_bytes(own)
            more += ["-device", f"loader,file={here / 'tree'},addr={at:#x},force-raw=on"]
        try:
            done = subprocess.run([*BOARD, *more], capture_output=True, text=True, timeout=60)
        except subprocess.TimeoutExpired as e:
            return f"no end after 60 seconds: {e.stdout}"
    return done.stdout + done.stderr


def judged(image, said, given=None, others=()):
    """What the firmware said, with a line on whether its memory map is right: the entries cover
    the RAM, one after the other, and the firmware, its tree and the other ranges, each with
    its kind, are all that is not free."""
    entries = [(int(a, 16), 4096 * int(n), kind) for a, n, kind in
               re.findall(r"^  (0x[0-9a-f]+) (\d+) pages, (.+?)\r?$", said, re.M)]
    at = RAM
    for start, length, _ in entries:
        if start != at:
            return f"{said}the map does not go on at {at:#x}\n"
        at += length
    if at != END:
        return f"{said}the map ends at {at:#x}\n"
    base, where = (int(re.search(rf"{name} at (0x[0-9a-f]+)", said)[1], 16)
                   for name in [r"lean-boot \S+", "device tree"])
    size = struct.unpack_from("<Q", image.read_bytes(), 16)[0]
    taken = [((base, size), "boot"), ((where, len(given or bytes(MEBIBYTE))), "boot data"), *others]
    for (start, length), kind in taken:
        for page in range(start & -4096, start + length, 4096):
            shown = next(k for s, n, k in entries if s <= page < s + n)
            if not shown.startswith(kind):
                return f"{said}the map has {page:#x} as {shown}, not {kind}\n"
    pages = sum(len(range(s & -4096, s + n, 4096)) for (s, n), _ in taken)
    if 4096 * pages != sum(n for _, n, kind in entries if kind != "free"):
        return f"{said}the map has too little free memory\n"
    return f"{said}the memory map is right\n"


def cases(image, planted):
    """Each test: its name, what it runs, and what must be printed."""
    fine = ["page tables on", "nothing to boot"]
    for base in [None, 0x4400_0000, END - 2 * MEBIBYTE]:
        stated = 0x4020_0000 if base is None else base
        yield (f"boots at {stated:#x}", lambda base=base: judged(image, boot(image, base)),
               [f"at {stated:#x},", f"Memory {RAM:#x} +{END - RAM:#x}", "map is right", *fine])

    at = 0x4400_0000

    def ask(asked, **more):
        return lambda: boot(planted, at, asked=asked, **more)

    agrees = "the processor agrees on"
    yield "page tables read back", ask(0), [agrees, *fine]
    yield "the end of boot services", ask(0), ["an old map key changes nothing, and the right one ends"]
    faults = [
        (1, "a write to code", "write to memory that is read-only"),
        (2, "a jump to data", "jump to memory that is not code"),
        (3, "a stack that is full", "access to an address that is not mapped"),
        (4, "a store to address 0", "access to an address that is not mapped"),
        (5, "a breakpoint", "breakpoint instruction"),
        (6, "a panic", "attempt to add with overflow"),
        (7, "a write to constants", "write to memory that is read-only"),
        (END, "a store past RAM", "access to an address that is not mapped"),
    ]
    for asked, name, said in faults:
        yield name, ask(asked), [agrees, f"planted fault {asked}", said]
    yield "the last page of RAM", ask(END - 4096), [agrees, "stored", "nothing to boot"]

    # A range that starts and ends inside a page hides both pages.
    own = {"at": OWN_TREE, "own": tree((HIDDEN + 1, 4096))}
    for page in [HIDDEN, HIDDEN + 4096]:
        yield (f"a hidden page at {page:#x}", ask(page, **own),
               [agrees, f"Unmapped {HIDDEN + 1:#x} +0x1000", f"FAR {page:#x}", "not mapped"])
    for page in [HIDDEN - 4096, HIDDEN + 8192]:
        yield f"a page beside it at {page:#x}", ask(page, **own), [agrees, "stored"]
    for name, start, said in [("firmware", at, "the firmware is not all in usable RAM"),
                              ("device tree", OWN_TREE, "the device tree is not all in usable RAM")]:
        yield (f"a hidden {name}", lambda start=start: boot(
            planted, at, at=OWN_TREE, own=tree((start, 4096))), [f"cannot start: {said}"])

    own = tree((HIDDEN + 1, 4096))
    yield ("the map with reserved memory", lambda: judged(
        image, boot(image, at, at=OWN_TREE, own=own), own,
        [((HIDDEN + 1, 4096), "reserved"), ((KEPT, 1), "boot data")]), ["map is right"])
    # RAM that comes in two parts is as good, but the same RAM twice makes no sense.
    middle = RAM + (END - RAM) // 2
    for name, first, said in [("two parts", middle, "map is right"),
                              ("parts that overlap", middle + 4096, "ranges of RAM overlap")]:
        parts = tree((HIDDEN, 4096), ram=[(RAM, first - RAM), (middle, END - middle)])
        yield (f"RAM in {name}", lambda parts=parts: judged(
            image, boot(image, at, at=OWN_TREE, own=parts), parts,
            [((HIDDEN, 4096), "reserved"), ((KEPT, 1), "boot data")]), [said])

    # Registers the tree does not give the console are not touched, so nothing is printed.
    for size, said in [(0x33, "silent"), (0x34, "nothing to boot")]:
        yield (f"a console of {size} bytes", lambda size=size: boot(
            image, at, at=OWN_TREE, own=tree((HIDDEN, 4096), size)) or "silent", [said])

    def cores():
        program = build("cores", "-p", "lean-boot-test") / "lean-boot-test"
        # With `-icount`, the counts of instructions are exact.
        command = [*QEMU, "-M", "virt", "-m", "128M", "-icount", "shift=0",
                   "-semihosting-config", "enable=on,target=native", "-kernel", str(program)]
        done = subprocess.run(command, capture_output=True, text=True, timeout=120)
        return f"{done.stdout}{done.stderr}exit {done.returncode}\n"

    yield ("the cores' answers", cores, ["compiled from Lean: 4003 answers agree",
                                         "written in Rust: 4003 answers agree",
                                         "compiled from Lean: 22406 answers agree",
                                         "written in Rust: 22406 answers agree",
                                         "instructions compiled from Lean", "exit 0"])


def main():
    (_, image), (_, planted) = firmware(), firmware(planted=True)
    listed = list(cases(image, planted))
    failed = 0
    with ThreadPoolExecutor(max_workers=4) as pool:
        for (name, _, wanted), said in zip(listed, pool.map(lambda case: case[1](), listed)):
            missing = [text for text in wanted if text not in said]
            failed += bool(missing)
            print(f"FAILED  {name}: no {missing} in:\n{said}" if missing else f"ok      {name}")
            for line in said.splitlines():
                if "instructions" in line:
                    print(f"        {line}")
    print(f"firmware: {len(listed) - failed} of {len(listed)} tests passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
