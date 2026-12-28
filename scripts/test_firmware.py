#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Runs the firmware and the cores' test program on an emulated Cortex-A76. With words, it runs
only the tests whose names hold one of them."""

import array
import functools
import json
import os
import pathlib
import random
import re
import socket
import struct
import subprocess
import sys
import tempfile
import time
import uuid
from concurrent.futures import ThreadPoolExecutor

import device_tree
import disk_images
import kept_disk
import linux
import qemu_tree
import secure_boot
import slh_dsa
from device_tree import Node, cells, wide
from rust_tools import build, firmware, program

QEMU = ["qemu-system-aarch64", "-cpu", "cortex-a76", "-nographic", "-nodefaults"]
BOARD = [*QEMU, "-M", "virt,gic-version=2", "-m", "1G", "-serial", "stdio", "-no-reboot",
         "-global", "virtio-mmio.force-legacy=false"]
# The board's RAM, and where QEMU puts the device tree beside a kernel this small.
RAM = 0x4000_0000
END = RAM + (1 << 30)
QEMU_TREE = 0x4800_0000
# Where a test puts a tree of its own, and pages nothing uses.
OWN_TREE = 0x5000_0000
PROGRAM = 0x5C00_0000
HIDDEN = 0x5400_0000
KEPT = 0x5800_0000
MEBIBYTE = 1 << 20
# A pool for devices that is just large enough for a disk, a console and a source of entropy.
POOL = (0x5600_0000, (65 + 3 + 1) * 4096)
# The same for a window, which is at the start of RAM, as Odo has it.
WINDOW = (RAM, POOL[1])
# The pool of the disk that keeps variables.
OWN_POOL = (0x5700_0000, 2 << 16)
# The disks of the tests: their size, the bytes of a block, and whether they can be written.
DISKS = [(3 * MEBIBYTE, 512, True), (MEBIBYTE, 512, False), (MEBIBYTE, 4096, True)]
# How many checks each part of the UEFI program makes.
CHECKS = [130, 84, 449, 190, 277, 404, 168, 134, 235, 24]


def tree(hidden, console=4096, ram=((RAM, END - RAM),), interface=0x1_0000, timer=True,
         distributor=0x800_0000, devices=0, pool=None, link=None, interrupt=79,
         trigger=1, window=None, seen=None, reserved=(), own=None):
    """A device tree of the board's RAM, console, interrupt controller, timer and PSCI, with one
    `no-map` range and one that is only reserved. The console and the controller's interface have
    this many bytes of registers. It has the board's last virtio devices, of which the last has
    this interrupt. The trigger is 1 for edges and 4 for levels. They name the pool and the
    window, or what has the number `link`. Devices see the window where it is, or else at `seen`. The
    reservation block has the ranges in `reserved`. With `own`, the first of the devices is another one, for the
    firmware's variables, with a pool in these places. It names it by the number 4, or has the properties in `own`."""
    two = {"#address-cells": cells(2), "#size-cells": cells(2)}
    kept = Node("reserved-memory", two, [Node("hidden", {"no-map": b"", "reg": wide(*hidden)}),
                                         Node("kept", {"reg": wide(KEPT, 1)})])
    if own:
        kept.children += [Node(f"own{i}", {
            "compatible": b"restricted-dma-pool\0", "reg": wide(*place), "phandle": cells(4)})
                          for i, place in enumerate(own.get("pools", [OWN_POOL]))]
    shared = {}
    if pool:
        kept.children.append(Node("pool", {
            "compatible": b"restricted-dma-pool\0", "reg": wide(*pool), "phandle": cells(2)}))
        shared = {"memory-region": cells(link or 2)}
    if window:
        shared |= {"interconnects": cells(link or 3), "interconnect-names": b"dma-mem\0"}
    children = [
        Node("memory", {"device_type": b"memory\0", "reg": b"".join(wide(*r) for r in ram)}),
        Node("psci", {"compatible": b"arm,psci-1.0\0", "method": b"hvc\0"}),
        Node("uart", {"compatible": b"arm,pl011\0", "reg": wide(0x900_0000, console)}),
        Node("gic", {"compatible": b"arm,cortex-a15-gic\0", "interrupt-controller": b"",
                     "#interrupt-cells": cells(3), "phandle": cells(1),
                     "reg": wide(distributor, 0x1_0000, 0x801_0000, interface)})]
    if timer:
        children.append(Node("timer", {"compatible": b"arm,armv8-timer\0", "interrupts": b"".join(
            cells(1, number, 0x104) for number in (13, 14, 11, 10))}))
    children.append(kept)
    children += [Node(f"virtio{i}", {
        "compatible": b"virtio,mmio\0", "reg": wide(0xa00_3e00 - 512 * i, 512),
        "interrupts": cells(0, interrupt - 32 - i, trigger), **shared})
                 for i in range(bool(own), devices + bool(own))]
    if own:
        children.append(Node("variables", {
            "compatible": b"virtio,mmio\0", "reg": wide(0xa00_3e00, 512), "status": b"reserved\0",
            **own.get("names", {"memory-region": cells(4)})}))
    if window:
        # It comes after the devices that name it.
        children.append(Node("window", {
            **two, "compatible": b"simple-bus\0", "phandle": cells(3), "#interconnect-cells": cells(0),
            "dma-ranges": wide(window[0] if seen is None else seen, *window)}))
    return device_tree.write(Node("", {**two, "interrupt-parent": cells(1)}, children), reserved)


def pattern(size):
    """What a disk of this size holds at first."""
    return array.array("Q", ((i * 0x9e3779b97f4a7c15 & (1 << 64) - 1) ^ i for i in range(size // 8)))


def volumes(file):
    """Disks with partitions and file systems, as pairs of what they hold and the bytes of a block.
    Every volume has the same files, and the program among them. The program knows what they hold."""
    files = {
        "EFI/BOOT/BOOTAA64.EFI": file,
        "Fragmented data.bin": bytes((i * 31 ^ i >> 8) & 255 for i in range(200_003)),
        "\u00dcn\u00efcode \u2713 name.txt": b"hello", "EMPTY.TXT": b"",
        "A folder/Deeper/still.txt": b"deep",
        **{f"many/File {i} with a rather long name.txt": b"%d" % i for i in range(150)}}
    fat12, fat16, fat32, large, last = (disk_images.volume(bits, count, files, *more) for bits, count, *more in [
        (12, 3000, 512, 2), (16, 5000, 512, 4), (32, 66_000), (16, 4200, 4096), (12, 1000, 4096)])
    # The space between the partitions keeps what ends one from being the start of the next.
    return [(disk_images.gpt([fat12, fat16, None, pattern(1024).tobytes(), fat32]), 512),
            (disk_images.mbr([fat16, None, None, fat12]), 512), (large, 4096),
            (disk_images.gpt([last], block=4096, damage=["header"]), 4096)]


def bootable(file):
    """Two disks. The first volume has the program that every disk can have, and each has the
    program by another name."""
    fat12 = disk_images.volume(12, 3000, {"EFI/BOOT/BOOTAA64.EFI": file, "first.efi": file}, 512, 2)
    fat16 = disk_images.volume(16, 5000, {"second.efi": file, "text.txt": b"no program"}, 512, 4)
    return [(disk_images.gpt([fat12, pattern(1024).tobytes()]), 512), (disk_images.mbr([fat16]), 512)]


def tiny(code, pages):
    """A UEFI program of these instructions, which has so many pages when it is loaded."""
    text = struct.pack(f"<{len(code)}I", *code)
    head = b"MZ".ljust(60, b"\0") + struct.pack("<I", 64)
    # One section, 240 bytes of optional header, and no relocations.
    head += b"PE\0\0" + struct.pack("<HHIIIHH", 0xAA64, 1, 0, 0, 0, 240, 0x22)
    head += struct.pack("<HBBIIIII", 0x20B, 0, 0, 512, 0, 0, 4096, 4096)
    head += struct.pack("<QIIHHHHHHIIIIHHQQQQII", 0, 4096, 512, 0, 0, 0, 0, 0, 0, 0, 4096 * pages, 512, 0,
                        10, 0, 0, 0, 0, 0, 0, 16) + bytes(128)
    head += struct.pack("<8sIIIIIIHHI", b".text", 4096 * (pages - 1), 4096, 512, 512, 0, 0, 0, 0, 0x6000_0020)
    return head.ljust(512, b"\0") + text.ljust(512, b"\0")


# Takes page after page of memory until none is left, and comes back. Its own are free then.
GREEDY = [
    0xA9BE7BFD, 0xF9000BF3,  # stp x29, x30, [sp, #-32]!; str x19, [sp, #16]
    0xF9403033,              # ldr x19, [x1, #96], the boot services
    0x52800000, 0x52800041,  # mov w0, #0; mov w1, #2, which is loader data on any page
    0xD2800022, 0x910063E3,  # mov x2, #1; add x3, sp, #24
    0xF9401668, 0xD63F0100,  # ldr x8, [x19, #40]; blr x8, which is AllocatePages
    0xB4FFFF40,              # cbz x0, back to the first mov
    0xD2800000, 0xF9400BF3,  # mov x0, #0; ldr x19, [sp, #16]
    0xA8C27BFD, 0xD65F03C0,  # ldp x29, x30, [sp], #32; ret
]
# Comes back at once.
SMALL = [0xD2800000, 0xD65F03C0]




def signed(file, number):
    """A program with another checksum and with signatures, which make no sense."""
    file = bytearray(file + bytes([number]) * 24)
    header = int.from_bytes(file[0x3c:0x40], "little")
    struct.pack_into("<I", file, header + 88, number)
    struct.pack_into("<2I", file, header + 168, len(file) - 24, 24)
    return bytes(file)


def allowing(contents, key=bytes(32), lowest=0):
    """What fills the page of an image with a list, and a key for signed ones."""
    return lambda image: secure_boot.filled(image, contents, key, lowest)


# The secret half of a key for signed lists, whose other half is public, and one more.
KEYS = [slh_dsa.key_from(bytes([i]) * 48) for i in (1, 2)]
# Where the firmware looks for a signed list.
ALLOWED = "EFI/LEANBOOT/ALLOWED.DB"


@functools.lru_cache
def allowed_later(number, *hashes, key=KEYS[0]):
    """The file with a signed list. It is the same each time."""
    message = secure_boot.message(number, hashes)
    return slh_dsa.sign(key, message) + message


def changed(file, at):
    """A file with one bit changed."""
    return file[:at] + bytes([file[at] ^ 1]) + file[at + 1:]


def oversized(contents):
    """The same, but the page says that the list is larger than the page."""
    def change(image):
        made = secure_boot.filled(image, contents)
        size = secure_boot.MARK + struct.pack("<Q", len(contents))
        return made.replace(size, secure_boot.MARK + struct.pack("<Q", secure_boot.PAGE))
    return change


def started(said):
    """What the firmware said, with how many programs started and how many Secure Boot refused."""
    said = said.replace("\r", "")
    refused = said.count("cannot be loaded: 0x800000000000000f")
    return f"{said}{said.count('BOOTAA64.EFI starts')} programs started\n{refused} programs were refused\n"


# The first read after a write fails, and later the first one of block 0x4e71, where the fourth
# partition of the disk with an MBR begins.
FAILS_ONCE = """[set-state]
event = "write_aio"
state = "1"
new_state = "2"
[inject-error]
event = "read_aio"
state = "2"
errno = "5"
once = "on"
[set-state]
event = "read_aio"
state = "2"
new_state = "3"
[inject-error]
event = "read_aio"
state = "3"
sector = "20081"
errno = "5"
once = "on"
"""


def damaged(seed):
    """Small disks with a few bytes changed in what the firmware reads first, from this seed."""
    numbers = random.Random(seed)
    files = {f"{'d' * (i % 3) or 'a'}/file number {i}.bin": bytes(range(256)) * i for i in range(60)}
    volumes = [disk_images.volume(bits, count, files, seed=seed)
               for bits, count in [(12, 4000), (16, 5000), (32, 66_000)]]
    disks = [disk_images.gpt(volumes[:2]), disk_images.mbr(volumes[1:]), volumes[1], volumes[2]]
    for i, disk in enumerate(disks):
        disks[i] = disk = bytearray(disk)
        # The header, the entries or the MBR of a disk, or the first block of its first volume.
        starts = [(0, 512), (34 * 512 if i == 0 else 8 * 512 if i == 1 else 0, 90)]
        if i == 0:
            starts += [(512, 92), (1024, 256), (len(disk) - 512, 92)]
        for _ in range(numbers.randint(1, 4)):
            start, size = numbers.choice(starts)
            disk[start + numbers.randrange(size)] = numbers.choice([0, 1, 255, numbers.randrange(256)])
    return [(bytes(disk), 512) for disk in disks]


def attach_volumes(here, disks):
    """Makes disks of these bytes, which may fail by QEMU's rules, and gives QEMU's options for them."""
    more = []
    # The last device is the first of the tree.
    for i, (contents, block, *rules) in enumerate(disks):
        (here / f"volume{i}").write_bytes(contents)
        if rules:
            (here / f"rules{i}").write_text(*rules)
        file = f"blkdebug:{here}/rules{i}:{here}/volume{i}" if rules else f"{here}/volume{i}"
        more += ["-drive", f"if=none,id=v{i},format=raw,file={file}", "-device",
                 f"virtio-blk-device,drive=v{i},logical_block_size={block},physical_block_size={block}"]
    return more


def attach(here):
    """Makes the disks, and gives QEMU's options for them, a console and entropy."""
    more = ["-chardev", f"file,id=c,path={here / 'console'}"]
    for i, (size, block, writable) in enumerate(DISKS):
        (here / f"disk{i}").write_bytes(pattern(size).tobytes())
        more += ["-drive", f"if=none,id=d{i},format=raw,file={here}/disk{i}"
                 f",readonly={'off' if writable else 'on'}", "-device",
                 f"virtio-blk-device,drive=d{i},logical_block_size={block},physical_block_size={block}"]
    return [*more, "-device", "virtio-serial-device", "-device", "virtconsole,chardev=c",
            "-device", "virtio-rng-device"]


def attached(here):
    """What came out of the devices: whether each disk holds what the program wrote, and the
    text on the console, with a mark for each control character."""
    said = ""
    for i, (size, _, writable) in enumerate(DISKS):
        wanted = pattern(size)
        if writable:
            # The third quarter of a writable disk is turned round.
            for at in range(size // 16, size // 16 + size // 32):
                wanted[at] ^= (1 << 64) - 1
        same = (here / f"disk{i}").read_bytes() == wanted.tobytes()
        said += f"disk {i} is {'right' if same else 'WRONG'}\n"
    return said + "console: " + ascii((here / "console").read_bytes().decode()) + "\n"


def boot(image, base=None, at=QEMU_TREE, own=None, asked=0, guest=None, devices=False, more=(),
         meet=None, disks=(), allowed=None):
    """Boots an image and returns what it printed. With a base, a stub jumps to it there, with
    the address of the tree in `x0` and what to ask for in `x1`. A guest is the file of a UEFI
    program and the part of it to begin with. With devices, what came out of them is added.
    The disks are pairs of what they hold and the bytes of a block. `allowed` makes an image with
    a list of programs from the image.
    `meet` talks to the running machine."""
    with tempfile.TemporaryDirectory() as directory:
        here = pathlib.Path(directory)
        more = list(more)
        if allowed is not None:
            made = allowed(image.read_bytes())
            image = here / "image"
            image.write_bytes(made)
        if base is None:
            more += ["-kernel", str(image)]
        else:
            # ldr x0, 1f; ldr x1, 2f; ldr x4, 3f; br x4; 1: 2: 3:
            code = [0x58000080, 0x580000a1, 0x580000c4, 0xd61f0080]
            (here / "stub").write_bytes(struct.pack("<4I3Q", *code, at, asked, base))
            more += ["-kernel", str(here / "stub"),
                     "-device", f"loader,file={image},addr={base:#x},force-raw=on"]
        if guest is not None:
            file, part = guest
            page = struct.pack("<2Q", len(file), part).ljust(4096, b"\0")
            (here / "guest").write_bytes(page + file)
            more += ["-device", f"loader,file={here / 'guest'},addr={PROGRAM:#x},force-raw=on"]
        if own is not None:
            (here / "tree").write_bytes(own)
            more += ["-device", f"loader,file={here / 'tree'},addr={at:#x},force-raw=on"]
        if devices:
            more += attach(here)
        more += attach_volumes(here, disks)
        if meet:
            return meet(here, more)
        try:
            done = subprocess.run([*BOARD, *more], capture_output=True, text=True, timeout=60)
        except subprocess.TimeoutExpired as e:
            return f"no end after 60 seconds: {e.stdout}"
        return done.stdout + done.stderr + (attached(here) if devices else "")


def session(here, more, area=POOL):
    """Types on the console of a running machine, and gives what it printed. Then looks at where
    the devices' queues are."""
    paths = [here / "terminal", here / "control"]
    ends = [socket.socket(socket.AF_UNIX) for _ in paths]
    for end, path in zip(ends, paths):
        end.bind(str(path))
        end.listen()
        end.settimeout(30)
    options = ["-chardev", f"socket,id=c,path={paths[0]}", "-qmp", f"unix:{paths[1]}",
               "-device", "virtio-serial-device", "-device", "virtconsole,chardev=c",
               "-device", "virtio-rng-device", "-drive", "if=none,id=d,driver=null-co,size=1M",
               "-device", "virtio-blk-device,drive=d"]
    machine = subprocess.Popen([*BOARD, *more, *options], stdin=subprocess.DEVNULL,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    said = ""
    try:
        terminal, control = (end.accept()[0] for end in ends)
        for end in (terminal, control):
            end.settimeout(20)

        def hear(text):
            nonlocal said
            while not said.endswith(text):
                heard = terminal.recv(4096)
                if not heard:
                    raise ConnectionError("the console was closed")
                said += heard.decode()

        hear("keys:\r\n")
        for keys, names in [
                (b"a", ["0000:0061"]), (b"\r", ["0000:000d"]), ("\u00e9z".encode(), ["0000:007a"]),
                (b"!!", ["0000:0021"] * 2), (b"\x7f", ["0000:0008"]), (b"\x1b[A", ["0001:0000"]),
                (b"\x1b", ["0017:0000"]), (b"\x1b[24~x", ["0016:0000", "0000:0078"]),
                (b"0123456789" * 5, [f"0000:003{i}" for i in range(10)] * 5)]:
            before = time.monotonic()
            terminal.sendall(keys)
            hear("".join(f"{name}\r\n" for name in names))
            if keys == b"\x1b" and time.monotonic() - before < 0.09:
                said += "an escape character was not waited for"
        # Half of a key, and then the rest of it.
        terminal.sendall(b"\x1b")
        time.sleep(0.02)
        terminal.sendall(b"[B")
        hear("0002:0000\r\n")
        where = queues(control, area)
        terminal.sendall(b"q")
        printed = machine.communicate(timeout=20)[0]
        return f"{said!r}\n{where}\n{printed}the session is over\n"
    except (OSError, subprocess.TimeoutExpired) as e:
        machine.kill()
        return f"{said!r}\n{e!r}\n{machine.communicate()[0]}"
    finally:
        for end in ends:
            end.close()


def queues(control, area):
    """Where the devices have their queues, by QEMU's own account."""
    stream = control.makefile("rw")

    def ask(name, **arguments):
        json.dump({"execute": name, "arguments": arguments}, stream)
        stream.flush()
        for line in stream:
            answer = json.loads(line)
            if "return" in answer or "error" in answer:
                return answer.get("return")

    stream.readline()
    ask("qmp_capabilities")
    places = []
    for device in ask("x-query-virtio"):
        for number in range(2):
            queue = ask("x-query-virtio-queue-status", path=device["path"], queue=number)
            if queue and queue["vring-desc"]:
                places += [queue["vring-desc"], queue["vring-avail"], queue["vring-used"]]
                seen = ask("x-query-virtio-queue-element", path=device["path"], queue=number, index=0)
                # A queue without a request has an empty one there.
                places += [part["addr"] for part in seen["descs"] if part["len"]] if seen else []
    start, size = area
    inside = sum(start <= place < start + size for place in places)
    return f"{inside} of {len(places)} addresses are in the {'pool' if area == POOL else 'window'}"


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


def ran(disk, path, option):
    """What is printed when an option has started the program."""
    return [f"{disk} {path} starts", "a started option: 3 checks, 0 failed", f"option {option} started this",
            "it came back with 0x0"]


# What the boot manager does with the options of the program's part 26.
TRIED = [
    " 00AB", *ran("GPT", "\\first.efi", "00AB"),
    "boot option 0001 is missing", "boot option 0002 is damaged", "boot option 0003 is not active",
    "boot option 0004", *ran("GPT", "\\first.efi", "0004"),
    "boot option 0005", *ran("MBR", "\\second.efi", "0005"), "GPT \\second.efi is not there",
    "boot option 0006", *ran("GPT", r"\EFI\BOOT\BOOTAA64.EFI", "0006"),
    "boot option 0007", "MBR \\text.txt cannot be loaded: 0x8000000000000003",
    "boot option 0008", "boot option 0009 is too long", "boot option 000C is not active",
    r"MBR \EFI\BOOT\BOOTAA64.EFI is not there", r"GPT \EFI\BOOT\BOOTAA64.EFI starts",
    "it came back with 0x800000000000000e", "nothing to boot"]


# What the program prints on the console, up to a string that is too long to repeat here.
PRINTED = (r"\x1b[0;37;40m\x1b[2J\x1b[H\x1b[?25h" r"H\xe9llo, w\xf6rld \u2014 \u2713\r\n" "A??B"
           "abcdefghijklmnopqrstuvwxyzabc")
DRAWN = r"\x1b[0;1;33;44m\x1b[5;4H\x1b[?25l\x1b[2J\x1b[H\x1b[2J\x1b[H"


def programs(planted, file):
    """The tests in which a program runs: the parts of ours that end well, one after the other,
    and those that must end the machine."""
    def start(part, **more):
        return lambda: boot(planted, 0x4400_0000, asked=PROGRAM | 1, guest=(file, part), **more)

    def all_parts():
        said = start(0, devices=True)()
        # The last part turns the machine off after boot services, so nobody is told.
        wrong = "FAILED" in said or "told of the reset" in said
        return said + ("a check failed\n" if wrong else "no check failed\n")

    right = [f"disk {i} is right" for i in range(len(DISKS))]
    names = ["tables", "memory", "events", "handles", "programs", "disks",
             "console, entropy and paths", "variables and the time", "packages and strings",
             "the end of boot services"]
    yield "a program that calls every service", all_parts, [
        "no check failed", *right, PRINTED, DRAWN, *(f"\n{name}: {count} checks, 0 failed" for name, count in
                            zip(names, CHECKS, strict=True))]
    own = {"at": OWN_TREE, "own": tree((HIDDEN, 4096), devices=5, pool=(POOL[0], 200 * 4096))}
    yield ("devices with a pool", start(5, devices=True, **own),
           [f"\ndisks: {CHECKS[5]} checks, 0 failed", *right, PRINTED, DRAWN])
    # Odo's interrupts are triggered by levels, and those of QEMU's board by edges.
    for kind, trigger in [("edges", 1), ("levels", 4)]:
        own = {"at": OWN_TREE,
               "own": tree((HIDDEN, 4096), devices=3, pool=POOL, trigger=trigger)}
        yield (f"a session by {kind}", start(20, meet=session, **own),
               ["17 of 17 addresses are in the pool", "the session: ", " checks, 0 failed", "is over"])
    # A window that the tree sets aside is kept out of all other use, and one that it does not is
    # ordinary memory. The devices keep to both.
    both = (RAM, 200 * 4096)
    for kind, window, pool, reserved in [("that is set aside", WINDOW, None, [WINDOW]),
                                         ("of ordinary memory", WINDOW, None, []),
                                         ("with a pool in it", both, WINDOW, [both])]:
        own = {"at": OWN_TREE, "own": tree((HIDDEN, 4096), devices=3, window=window, pool=pool, trigger=4,
                                           reserved=reserved)}
        yield (f"a session in a window {kind}",
               start(20, meet=lambda here, more: session(here, more, WINDOW), **own),
               ["17 of 17 addresses are in the window", "the session: ", " checks, 0 failed", "is over"])
    own = {"at": OWN_TREE, "own": tree((HIDDEN, 4096), devices=5, window=both, reserved=[both, (KEPT + 1, 1)])}
    yield ("memory that the reservation block sets aside", start(41, devices=True, **own),
           ["memory that is set aside: ", " checks, 0 failed"])
    yield ("a machine without a console", start(22),
           ["text for \u2713 anybody", "\na plain console: 3 checks, 0 failed"])
    slow = ["-blockdev", "null-co,node-name=n,size=1048576,latency-ns=13000000000",
            "-device", "virtio-blk-device,drive=n"]
    yield "a disk that does not answer", start(21, more=slow), ["\na slow disk: 5 checks, 0 failed"]
    yield ("files on four disks", lambda: start(23, disks=volumes(file))(), [
        "has a GUID partition table\n", "has an MBR\n",
        "has a second GUID partition table, and the first is damaged",
        "  partition 1 at 0x22 +", "  partition 5 at ", "  FAT12 at 0x22, 3000 clusters",
        "FAT16 at 0x8, 5000 clusters", "FAT16 at 0x0, 4200 clusters", ", 66000 clusters",
        "FAT12 at 0x6, 1000 clusters", "\nfiles: 2494 checks, 0 failed", "  partition at 0x4e71 is gone"])
    yield ("a disk that fails once", lambda: start(25, disks=[(*volumes(file)[1], FAILS_ONCE)])(),
           ["\na failing disk: ", " checks, 0 failed"])
    def tried():
        said = start(26, disks=bootable(file))().replace("\r", "")
        said = re.sub(r"VenHw\(\S+?\)/HD\(1,(GPT|MBR),\S+?\)/", r"\1 ", said)
        # What the boot manager did, without the addresses of the programs.
        done = [line for line in said.partition("boot option")[2].splitlines() if " at 0x" not in line]
        return "right order\n" if done == TRIED else said + "\n".join(map(repr, done))

    yield "load options", tried, ["right order"]
    yield ("a started option that does not end", start(27, disks=bootable(file), more=["-icount", "shift=9"]),
           ["200 seconds", "the watchdog timer has run out"])

    def full():
        # The 7 pages that the first one leaves are enough to load the second, and not for its bytes too.
        files = {"greedy.efi": tiny(GREEDY, 7), "small.efi": tiny(SMALL, 2)}
        disk = disk_images.gpt([disk_images.volume(12, 3000, files, 512, 2)])
        said = start(40, disks=[(disk, 512)])().replace("\r", "")
        return re.sub(r"\n[^\n]* at 0x[^\n]*|VenHw\(\S+?\)/HD\(\S+?\)/", "", said)

    yield "a machine without memory for load options", full, [
        "boot option 0001\n\\greedy.efi starts\nit came back with 0x0\n"
        "boot option 0002\n\\small.efi cannot have its load options: 0x8000000000000009\n"
        "boot option 0003\n\\small.efi starts\nit came back with 0x0\n"]
    alone = secure_boot.listed([secure_boot.hashed(file)])
    yield "programs from memory with Secure Boot", start(42, allowed=allowing(alone)), ["\nSecure Boot: ", " checks, 0 failed"]
    # The image allows nothing by itself, and `db` has its list and the signed one.
    yield ("programs from memory with a signed list", lambda: start(
        43, allowed=allowing(secure_boot.listed([]), KEYS[0][32:]), disks=[(disk_images.gpt([disk_images.volume(
            12, 3000, {ALLOWED: allowed_later(1, secure_boot.hashed(file))}, 512, 2)]), 512)])(),
        ["the signed list is good", "\nSecure Boot: ", " checks, 0 failed"])
    yield "runtime services at new addresses", start(29), ["\nnew addresses: ", " checks, 0 failed"]

    def system():
        files = linux.system(linux.UBUNTU)
        disk = disk_images.gpt([disk_images.volume(16, 55_000, files, each=4)])
        said = start(28, disks=[(disk, 512)])()
        return said + ("Linux complains" if "firmware bug" in said.lower() else "Linux has no complaints")

    yield ("Linux through its EFI stub", system, [
        "linux.efi starts", "efi: EFI v2.11 by lean-boot", "user space runs", "mounting the variables: 00000",
        "reading the variable: 00026\na variable of the test", "opening it for writing: error 00030",
        "reboot: Restarting system", "Linux has no complaints"])
    for seed in range(4):
        yield (f"damaged disks, seed {seed}", lambda seed=seed: start(24, disks=damaged(seed))(),
               ["\ndamaged disks: ", " checks, 0 failed", " files and directories"])
    for part, name, said in [
            (10, "a program that writes to its code", "write to memory that is read-only"),
            (11, "a program that writes to its constants", "write to memory that is read-only"),
            (12, "a program that runs code on the stack", "jump to memory that is not code"),
            (13, "a program that runs its data", "jump to memory that is not code"),
            (14, "code in memory that was given back", "jump to memory that is not code"),
            (15, "a program that never ends", "the watchdog timer has run out"),
            (16, "a program that comes back too late", "stopped: a program came back after"),
            (17, "a program that hears of the reset", "told of the reset, call 3")]:
        yield name, start(part), [said]


# A machine with a disk for variables that lasts from one start to the next, and two disks with programs.
OWN = {"own": {"pools": [OWN_POOL]}, "devices": 2, "pool": (POOL[0], 130 * 4096)}


class Lasting:
    """Starts of machines with the same disk for variables."""

    def __init__(self, image, file, contents=bytes(kept_disk.SIZE)):
        self.image, self.file, self.disk, self.steps = image, file, contents, []

    def start(self, part=None, options=kept_disk.LOGGED, allowed=None, disks=None, others=(), whole=None, **more):
        """Starts one with a tree like this, or this whole one, and the program from memory if there is a part of it to do."""
        with tempfile.TemporaryDirectory() as directory:
            here = pathlib.Path(directory)
            (here / "kept").write_bytes(self.disk)
            (here / "log").touch()
            options = [word.replace("KEPT", f"{here}/kept").replace("LOG", f"{here}/log") for word in options]
            asked = {} if part is None else {"asked": PROGRAM | 1, "guest": (self.file, part)}
            said = boot(self.image, 0x4400_0000, at=OWN_TREE, own=whole or tree((HIDDEN, 4096), **{**OWN, **more}),
                        more=[*options, *others], disks=bootable(self.file) if disks is None else disks,
                        allowed=allowed, **asked).replace("\r", "")
            log = (here / "log").read_bytes()
            before, self.disk = self.disk, (here / "kept").read_bytes()
            steps = kept_disk.written(log) if log else []
            for step in steps:
                before = kept_disk.put(before, *step) if step else before
            if log and before != self.disk:
                said += "the log is not what was written\n"
            self.steps += steps
            return said


def came(said):
    """What the boot manager did: the options that ran, and whether it came to its end."""
    return re.findall(r"option (\w+) started this|(the disk is not used|nothing to boot|FAILED|not used)", said)


def lasting(planted, file):
    """The tests of the disk for variables."""
    ran = [("0002", ""), ("0001", ""), ("", "nothing to boot")]

    def restarts():
        machine = Lasting(planted, file)
        said = machine.start(44)
        saves = len(machine.steps) // 2
        for part, wanted in [(None, ran), (45, ran[1:]), (None, ran[1:])]:
            again = machine.start(part)
            said += again + ("" if came(again) == wanted else f"{came(again)}, not {wanted}\n")
        # Each start looks whether what comes from the disk is what it was, and saves only what is new.
        return f"{said}{saves} and {len(machine.steps) // 2 - saves} saves\n"

    yield "variables that last", restarts, [
        "lasting variables: 11 checks, 0 failed", "variables at 0xa003e00, ", "what is left: 4 checks, 0 failed",
        "6 and 1 saves"]

    def cut_at(steps, right):
        """Starts a machine after every cut, and compares what it does with what it must do in turn."""
        seen, count = {}, 0

        def after(disk):
            if disk not in seen:
                said = Lasting(planted, file, disk).start()
                good = "variables at 0xa003e00, " in said and came(said)[-1:] == ran[-1:]
                seen[disk] = came(said) if good else said
            return seen[disk]

        said, ways = "", []
        for old, new, torn in kept_disk.cuts(bytes(kept_disk.SIZE), steps):
            ways += [after(old), after(new)]
            for disk in torn:
                count += 1
                if after(disk) not in ways[-2:]:
                    said += f"{after(disk)}, not one of {ways[-2:]}\n"
        met = [way for i, way in enumerate(ways) if i == 0 or way != ways[i - 1]]
        return said + (f"{count} cuts are right\n" if not said and met == right else f"{met}\n")

    def cut():
        machine = Lasting(planted, file)
        machine.start(44)
        machine.start()
        return cut_at(machine.steps, [ran[2:], ran[1:], ran, ran[1:]])

    yield "a power cut in every write of variables", cut, ["14 cuts are right"]

    # The operating system saves, too.
    def system():
        machine = Lasting(planted, file)
        said = machine.start(50)
        again = machine.start()
        return said + again + ("in the new order\n" if came(again) == ran else f"{came(again)}\n")

    yield "variables that an operating system saves", system, [
        "saved by the system: 30 checks, 0 failed", "bytes of stack", "in the new order"]

    def moved():
        machine = Lasting(planted, file)
        said = machine.start(54)
        _, last = [step for step in machine.steps if step][-1]
        return said + ("the last one is on the disk\n" if b"the new place" in last else "")

    yield "variables that are saved at new addresses", moved, [
        "\nnew addresses: ", " checks, 0 failed", "the last one is on the disk"]

    def cut_later():
        machine = Lasting(planted, file)
        machine.start(50)
        return cut_at(machine.steps, [ran[2:], ran[1:2] + ran[2:], ran])

    yield "a power cut in every write of an operating system", cut_later, ["cuts are right"]

    def silent():
        machine = Lasting(planted, file)
        machine.start(44)
        return machine.start(51, kept_disk.STUCK)

    yield "a disk for variables that does not answer the operating system", silent, [
        "\nsilent for the system: 9 checks, 0 failed"]

    def overtaken():
        machine = Lasting(planted, file)
        said = machine.start(52, kept_disk.SHOWN, devices=3)
        # The mark, one copy, and what somebody else has changed in it.
        writes = [at for at, _ in filter(None, machine.steps)]
        return said + ("nothing else is written\n" if writes == [0, 0x1_0000, 0x1_0000] else f"{writes}\n")

    yield "a disk for variables that somebody else has written to", overtaken, [
        "\novertaken: ", " checks, 0 failed", "nothing else is written"]

    def hibernation():
        files = linux.system(linux.DEBIAN)
        disk = disk_images.gpt([disk_images.volume(16, 55_000, files, each=4)])
        machine, said = Lasting(planted, file), ""
        with tempfile.TemporaryDirectory() as directory:
            memory = pathlib.Path(directory) / "memory"
            memory.write_bytes(linux.empty_swap(768 * MEBIBYTE))
            os.truncate(memory, 768 * MEBIBYTE)
            root = qemu_tree.read(BOARD, pathlib.Path(directory))
            qemu_tree.keep(root, OWN_POOL)
            for _ in range(2):
                said += machine.start(28, disks=[(disk, 512)], whole=device_tree.write(root), others=[
                    "-drive", f"if=none,id=m,file={memory},format=raw", "-device", "virtio-blk-device,drive=m"])
        names = [name for name in ["Before", "Between", "After"] if name.encode("utf-16le") in machine.disk]
        return f"{said}{names} are on the disk\n"

    yield "variables that Linux saves before and after hibernation", hibernation, [
        "writing before: 00010", "writing in between: 00011", "slept: 00004", "writing after: 00009",
        "['Before', 'Between', 'After'] are on the disk"]

    # Disks that are not used, by what the tree or the disk says. Nothing is written to any.
    full = disk_images.gpt([pattern(MEBIBYTE).tobytes()])
    pools = lambda *places: {"own": {"pools": places}}
    names = lambda **names: {"own": {"names": {key.replace("_", "-"): value for key, value in names.items()}}}
    none, shared = "it has no pool", "another device has its pool too"
    small = "its pool is too small, or not of whole frames"
    window = names(interconnects=cells(3), interconnect_names=b"dma-mem\0")
    for name, why, disk, options, more in [
            ("without a pool", none, None, None, names()),
            ("with a pool that is missing", none, None, None, names(memory_region=cells(9))),
            ("with a window", none, None, None, {**window, "pool": None, "window": WINDOW}),
            ("with a window that also has a pool's number", none, None, None, {
                "own": {"names": {"memory-region": cells(3)}}, "pool": None, "window": WINDOW}),
            ("with the pool of the others", shared, None, None, {**names(memory_region=cells(2)),
                                                                 "pool": (POOL[0], 9 << 16)}),
            ("with two pools of the same number", none, None, None, pools(OWN_POOL, (OWN_POOL[0] + OWN_POOL[1], OWN_POOL[1]))),
            ("with a pool of one frame", small, None, None, pools((OWN_POOL[0], 1 << 16))),
            ("with a pool between frames", small, None, None, pools((OWN_POOL[0] + 4096, 2 << 16))),
            ("with a pool that is not in RAM", "its pool or window is not all in usable RAM", None, None,
             pools((0x3000_0000, 2 << 16))),
            ("that is somebody else's", "it holds something else", full, None, {}),
            ("that is damaged at its start", "it holds something else", b"\1" + bytes(kept_disk.SIZE - 1), None, {}),
            ("that is too small", "it is too small", bytes(kept_disk.SIZE - 4096), None, {}),
            ("that cannot be written", "it cannot be written, or not flushed", None, kept_disk.READ_ONLY, {}),
            ("that cannot be flushed", "it cannot be written, or not flushed", None, kept_disk.NO_FLUSH, {}),
            ("that does not answer", "it cannot be read", None, kept_disk.SLOW, {})]:
        def refused(disk=disk, options=options, more=more):
            machine = Lasting(planted, file, disk or bytes(kept_disk.SIZE))
            before = machine.disk
            # The program saves nothing, and the variables are gone at the next start.
            said = machine.start(47, options or kept_disk.LOGGED, **more)
            return said + ("the disk is as it was\n" if machine.disk == before and not machine.steps else "CHANGED\n")
        yield (f"a disk for variables {name}", refused,
               [f"variables at 0xa003e00 not used: {why}\n", "\nwithout a disk: 3 checks, 0 failed",
                "option 0001 started this", "nothing to boot", "the disk is as it was"])


    def failing(options, part=None):
        machine = Lasting(planted, file)
        machine.start(44)
        # The next option was saved, and it stays on the disk: so it must not be followed.
        said = machine.start(part, options)
        return said + ("only the order is followed\n" if came(said) == ran[1:] else "")

    yield "a disk for variables that gets stuck", lambda: failing(kept_disk.STUCK, 46), [
        "\na silent disk: 8 checks, 0 failed", "variables not saved: their disk has failed",
        "BootNext is not followed", "only the order is followed"]
    yield "a disk for variables that cannot be written any more", lambda: failing(kept_disk.FAILS), [
        "variables not saved: their disk has failed", "BootNext is not followed", "only the order is followed"]

    # What somebody else has put on the disk: variables that only the firmware may write, and some that weaken shim.
    everywhere, lists, ours = (guid.bytes_le for guid in map(uuid.UUID, [
        "8be4df61-93ca-11d2-aa0d-00e098032b8c", "d719b2cb-3d3a-4596-a3bc-dad00e67656f",
        "00000001-0002-0003-0404-040404040404"]))
    theirs = [(everywhere, "SecureBoot", 7, b"\0"), (everywhere, "SetupMode", 7, b"\1"), (everywhere, "PK", 7, b"key"),
              (lists, "db", 7, b"a list"), (lists, "dbx", 3, b"a list"), (ours, "Early", 3, b"x"),
              (ours, "Volatile", 6, b"x"), (ours, "Lasts", 7, b"one that is good")]
    everything = secure_boot.listed([*(bytes([i]) * 32 for i in range(1, secure_boot.MOST)), secure_boot.hashed(file)])
    for name, part, allowed in [("", 48, None), (" with Secure Boot", 49, allowing(everything))]:
        yield (f"a disk with variables that are the firmware's own{name}", lambda part=part, allowed=allowed: Lasting(
            planted, file, kept_disk.saved(kept_disk.copied(1, theirs))).start(part, allowed=allowed),
            ["variables at 0xa003e00, ", "\nvariables of somebody else: 7 checks, 0 failed", "nothing to boot"])
    # The older copy counts, since the checksum of the newer one is wrong.
    older, newer = kept_disk.copied(5, theirs[-1:]), kept_disk.copied(6, theirs)
    yield ("a disk with a copy that is damaged", lambda: Lasting(planted, file, kept_disk.saved(
        older, changed(newer, 60))).start(), ["variables at 0xa003e00, 72 bytes", "nothing to boot"])
    # They fit beside the firmware's own variables, but not beside a long list.
    large = [(ours, f"Large{i}", 7, bytes([i]) * 16_000) for i in range(4)]
    for name, allowed, said in [("", None, "variables at 0xa003e00, 64224 bytes"),
                                (" and a long list", allowing(everything), "variables not kept: they leave no room")]:
        yield (f"a disk with many variables{name}", lambda allowed=allowed: Lasting(
            planted, file, kept_disk.saved(kept_disk.copied(1, large))).start(allowed=allowed), [said, "nothing to boot"])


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
    block = tree((HIDDEN, 4096), window=WINDOW, reserved=[WINDOW, (KEPT + 8192, 1)])
    yield ("the map with a reservation block", lambda: judged(
        image, boot(image, at, at=OWN_TREE, own=block), block,
        [((HIDDEN, 4096), "reserved"), ((KEPT, 1), "boot data"), (WINDOW, "boot data"),
         ((KEPT + 8192, 1), "boot data")]), ["map is right"])
    # RAM that comes in two parts is as good, but the same RAM twice makes no sense.
    middle = RAM + (END - RAM) // 2
    for name, first, said in [("two parts", middle, "map is right"),
                              ("parts that overlap", middle + 4096, "ranges of RAM overlap")]:
        parts = tree((HIDDEN, 4096), ram=[(RAM, first - RAM), (middle, END - middle)])
        yield (f"RAM in {name}", lambda parts=parts: judged(
            image, boot(image, at, at=OWN_TREE, own=parts), parts,
            [((HIDDEN, 4096), "reserved"), ((KEPT, 1), "boot data")]), [said])

    for name, wrong in [("too few interrupt registers", {"interface": 0x13}),
                        ("no timer", {"timer": False})]:
        odd = tree((HIDDEN, 4096), **wrong)
        yield (name, lambda odd=odd: boot(image, at, at=OWN_TREE, own=odd),
               ["cannot start: there is no usable GICv2, or no timer"])

    # Memory that nobody may map is RAM all the same, so no device is there.
    odd = tree((HIDDEN, 0x1_0000), distributor=HIDDEN)
    yield ("a device in hidden memory", lambda odd=odd: boot(image, at, at=OWN_TREE, own=odd),
           ["cannot start: the registers of a device are inside RAM"])

    # Devices that do not get what they need are left out, and the start goes on.
    missing, small = "its pool or window is missing", "its pool or window is too small"
    window = {"pool": None, "window": WINDOW}
    tiny_window = (RAM, 64 * 4096)
    for name, said, wrong in [
            ("a pool that is missing", missing, {"link": 9}),
            ("a pool that is too small", small, {"pool": (POOL[0], 64 * 4096)}),
            ("a pool with a hidden page", small, {"pool": (HIDDEN, 65 * 4096)}),
            ("a window that is missing", missing, {**window, "link": 9}),
            ("a window that devices see elsewhere", missing, {**window, "seen": 0}),
            ("a window that is too small", small, {**window, "window": tiny_window}),
            ("a window that is set aside and too small", small,
             {**window, "window": tiny_window, "reserved": [tiny_window]}),
            ("a window of which a part is reserved", small, {**window, "reserved": [(RAM + 8192, 4096 * 9)]}),
            ("a window with another reservation in it", small,
             {**window, "reserved": [WINDOW, (RAM + 8192, 4096 * 9)]}),
            ("a window with a hidden page", small, {**window, "window": (HIDDEN, 65 * 4096)}),
            ("an interrupt that is not there", "its interrupt does not work", {"interrupt": 1019})]:
        odd = tree((HIDDEN, 4096), **{"devices": 1, "pool": POOL, **wrong})
        yield (name, lambda odd=odd: boot(image, at, at=OWN_TREE, own=odd, more=[
            "-drive", "if=none,id=d,driver=null-co,size=1M", "-device", "virtio-blk-device,drive=d"]),
            [f"device at 0xa003e00 not used: {said}", "nothing to boot"])

    # With Secure Boot only a program on the list starts, whatever its checksum and signatures are.
    good, bad = signed(tiny(SMALL, 2), 7), signed(tiny([0xD2800020, *SMALL[1:]], 2), 8)
    disks = [(disk_images.gpt([disk_images.volume(12, 3000, {"EFI/BOOT/BOOTAA64.EFI": one}, 512, 2)]), 512)
             for one in (bad, good)]
    hashes = [secure_boot.hashed(one) for one in (tiny(SMALL, 2), bad)]
    full = secure_boot.listed([*(bytes([i]) * 32 for i in range(1, secure_boot.MOST)), hashes[0]])
    denied = f"no list has the program {hashes[1].hex()}\n"
    # A list that is damaged, or that says it is larger, has no program on it.
    for name, change, starts in [
            ("a program on the list", allowing(secure_boot.listed(hashes[:1])), 1),
            ("a program on a list that is full", allowing(full), 1),
            ("two programs on the list", allowing(secure_boot.listed(hashes)), 2),
            ("a list of other programs", allowing(secure_boot.listed([bytes(32)])), 0),
            ("a list that is damaged", allowing(secure_boot.listed(hashes)[:-1]), 0),
            ("a list that is larger than its page", oversized(secure_boot.listed(hashes)), 0),
            ("no list", None, 2)]:
        yield (name, lambda change=change: started(boot(image, at, disks=disks, allowed=change)),
               [f"{starts} programs started", f"{2 - starts} programs were refused", "nothing to boot",
                *([denied] if starts < 2 else [])])

    # The image allows the second program and lists that are signed with the first key and have the number 5 or
    # more. The first program is newer than the image.
    here = allowing(secure_boot.listed(hashes[:1]), KEYS[0][32:], 5)
    good_list, last = allowed_later, [bytes([i]) * 32 for i in range(1, secure_boot.MOST_SIGNED)]
    for name, image_has, files, starts, said in [
            ("a new program without a signed list", here, [lambda: None], 1, "no signed list"),
            ("a new program after a list for it is signed", here,
             [lambda: good_list(5, hashes[1])], 2, "the signed list is good"),
            ("a signed list with a higher number", here, [lambda: good_list(6, hashes[1])], 2, "the signed list is good"),
            ("a signed list that is full", here, [lambda: good_list(5, *last, hashes[1])], 2, "the signed list is good"),
            ("a signed list that is too large", here,
             [lambda: good_list(5, *last, hashes[1]) + bytes(48)], 1, "refused: it is too large"),
            ("a signed list on the second disk", here, [lambda: None, lambda: good_list(5, hashes[1])], 2,
             "the signed list is good"),
            ("a signed list after one that is damaged", here,
             [lambda: changed(good_list(5, hashes[1]), 0), lambda: good_list(5, hashes[1])], 1,
             "refused: its signature is not right"),
            ("a signed list with another hash", here, [lambda: changed(good_list(5, bytes(32)), -1)], 1,
             "refused: its signature is not right"),
            ("a signed list with a changed number", here,
             [lambda: changed(good_list(4, hashes[1]), slh_dsa.SIGNATURE + 16)], 1,
             "refused: its signature is not right"),
            ("a signed list with a changed signature", here, [lambda: changed(good_list(5, hashes[1]), 7000)], 1,
             "refused: its signature is not right"),
            ("a signed list with a number that is too low", here, [lambda: good_list(4, hashes[1])], 1,
             "or its number is too low"),
            ("a signed list by another key", here, [lambda: good_list(5, hashes[1], key=KEYS[1])], 1,
             "refused: its signature is not right"),
            ("a signed list that is cut off", here, [lambda: good_list(5, hashes[1])[:7879]], 1,
             "its form is not right"),
            ("a signed list and an image without a key", allowing(secure_boot.listed(hashes[:1])),
             [lambda: good_list(5, hashes[1])], 1, "nothing to boot"),
            ("a signed list and an image without Secure Boot", None, [lambda: changed(good_list(5), 0)], 2,
             "nothing to boot")]:
        def later(files=files, change=image_has):
            lists = [file() for file in files] + [None] * (2 - len(files))
            disks = [(disk_images.gpt([disk_images.volume(12, 3000, {"EFI/BOOT/BOOTAA64.EFI": one, **(
                {ALLOWED: file} if file else {})}, 512, 2)]), 512) for one, file in zip((good, bad), lists)]
            # The board has its first disk at the last place.
            return started(boot(image, at, disks=disks[::-1], allowed=change))
        yield (name, later, [said, f"{starts} programs started", f"{2 - starts} programs were refused",
                             *([denied] if starts < 2 else [])])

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

    yield ("the cores' answers", cores, ["device tree, compiled from Lean: 4005 answers agree",
                                         "device tree, written in Rust: 4005 answers agree",
                                         "compiled from Lean: 4003 answers agree",
                                         "written in Rust: 4003 answers agree",
                                         "compiled from Lean: 22406 answers agree",
                                         "written in Rust: 22406 answers agree",
                                         "compiled from Lean: 17920 answers agree",
                                         "written in Rust: 17920 answers agree",
                                         "compiled from Lean: 12362 answers agree",
                                         "written in Rust: 12362 answers agree",
                                         "compiled from Lean: 9360 answers agree",
                                         "written in Rust: 9360 answers agree",
                                         "compiled from Lean: 13800 answers agree",
                                         "written in Rust: 13800 answers agree",
                                         "partition tables, compiled from Lean: 4000 answers agree",
                                         "partition tables, written in Rust: 4000 answers agree",
                                         "FAT volumes, compiled from Lean: 4000 answers agree",
                                         "FAT volumes, written in Rust: 4000 answers agree",
                                         "directories, compiled from Lean: 6457 answers agree",
                                         "directories, written in Rust: 6457 answers agree",
                                         "dates, compiled from Lean: 4381 answers agree",
                                         "dates, written in Rust: 4381 answers agree",
                                         "packages, compiled from Lean: 18620 answers agree",
                                         "packages, written in Rust: 18620 answers agree",
                                         "variables, compiled from Lean: 9500 answers agree",
                                         "variables, written in Rust: 9500 answers agree",
                                         "on a disk, compiled from Lean: 3495 answers agree",
                                         "on a disk, written in Rust: 3495 answers agree",
                                         "SHA-256, compiled from Lean: 17287 answers agree",
                                         "SHA-256, written in Rust: 17287 answers agree",
                                         "hashed bytes, compiled from Lean: 7185 answers agree",
                                         "hashed bytes, written in Rust: 7185 answers agree",
                                         "hash lists, compiled from Lean: 1939 answers agree",
                                         "hash lists, written in Rust: 1939 answers agree",
                                         "signed lists, compiled from Lean: 262 answers agree",
                                         "signed lists, written in Rust: 262 answers agree",
                                         "signatures, compiled from Lean: 16 answers agree",
                                         "signatures, written in Rust: 16 answers agree",
                                         "instructions compiled from Lean", "exit 0"])


def main():
    (_, image), (_, planted) = firmware(), firmware("planted-faults")
    words, file = sys.argv[1:], program().read_bytes()
    listed = [case for case in [*cases(image, planted), *programs(planted, file), *lasting(planted, file)]
              if not words or any(word in case[0] for word in words)]
    failed = 0 if listed else 1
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
