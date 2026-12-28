#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Starts the released firmware with device trees and disks that are damaged from fixed seeds, and
with a disk whose backend lies, for programs or for variables, and in the last kind an operating system saves there. Whatever they hold, the firmware must come to an end without a
fault of its own. Every other start has Secure Boot, with a signed list on the disks. With words, it
runs only the kinds whose names hold one of them. With `--seed N`, only that seed."""

import collections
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
import zlib
from concurrent.futures import ThreadPoolExecutor

import disk_images
import kept_disk
import secure_boot
from hostile_disk import HostileDisk
from rust_tools import firmware, llvm, run
from test_firmware import program as test_program
from test_firmware import (ALLOWED, BOARD, HIDDEN, KEPT, KEYS, OWN_POOL, OWN_TREE, POOL, PROGRAM, RAM, SMALL, allowed_later, attach_volumes,
                           tiny, tree)

BASE = 0x4400_0000
# How long the firmware may take, in seconds, with a disk that does not answer several times.
PATIENCE = 90
# How long a damaged tree may keep it from the end before it is asked whether it sleeps.
QUIET = 12
# And one from which nothing was printed. A tree without a console, or one that cannot be read.
MUTE = 2
WFI = 0xD503_207F


def program():
    """A program that comes back at once, wherever it is entered, in a file of several requests."""
    file = bytearray(tiny(SMALL, 2))
    file[512:1024] = struct.pack("<2I", *SMALL) * 64
    return bytes(file) + bytes(300_000)


def files():
    """What the disks hold: the program, and a signed list that allows it."""
    return {"EFI/BOOT/BOOTAA64.EFI": program(), ALLOWED: allowed_later(1, secure_boot.hashed(program()))}


def damage(numbers, data, starts, most=4):
    """Changes a few bytes, or a whole number, in one of these ranges at a time."""
    data = bytearray(data)
    for _ in range(numbers.randint(1, most)):
        start, size = numbers.choice(starts)
        at = start + numbers.randrange(size)
        new = bytes(numbers.choice([0, 1, 2, 127, 128, 254, 255, numbers.randrange(256)])
                    for _ in range(numbers.choice([1, 1, 2, 4])))
        data[at:at + len(new)] = new
    return bytes(data)


def damaged_tree(seed):
    """A tree of the board with some bytes changed anywhere."""
    good = tree((HIDDEN, 4096), devices=3, pool=POOL)
    # Most trees with more damage are refused at once.
    return damage(random.Random(seed), good, [(0, len(good))], 1 + seed % 2)


def damaged_disks(seed):
    """Four disks with the program, damaged in what the firmware reads on the way to it: the
    partition tables, the start of a volume, its allocation tables, its directories, the headers of the program,
    or the signed list."""
    numbers, file = random.Random(seed), program()
    disks = []
    for bits, count in [(12, 3000), (16, 5000), (32, 66_000), (16, 5000)]:
        those = {**files(), "a longer name.txt": b"text", "EFI/other/x.efi": b""}
        volume = disk_images.volume(bits, count, those, seed=seed)
        table = int.from_bytes(volume[14:16], "little") * 512
        names = [found.start() & -512 for found in re.finditer(rb"EFI        |BOOT       |BOOTAA64EFI|LEANBOOT   |ALLOWED DB ", volume)]
        head = volume.index(file[:512])
        starts = [[(0, 90)], [(table, 1000 if bits == 12 else 1500)], [(at, 512) for at in names],
                  [(head, 400)], [(volume.index(those[ALLOWED][:512]), 512), (volume.index(those[ALLOWED][-276:]), 276)]]
        whole = disk_images.gpt([volume]) if len(disks) % 2 == 0 else disk_images.mbr([volume])
        first = whole.index(volume[:512])
        tables = [(0, 512), (512, 92), (1024, 256), (len(whole) - 512, 92)] if len(disks) % 2 == 0 else [(440, 72)]
        starts = [[(first + at, size) for at, size in part] for part in starts] + [tables]
        disks.append((damage(numbers, whole, numbers.choice(starts)), 512))
    return disks


class Machine:
    """A machine with the firmware, and what became of it."""

    def __init__(self, image, here, tree, more, patience, may_sleep=False, first=(), asked=0):
        (here / "stub").write_bytes(struct.pack("<4I3Q", 0x58000080, 0x580000A1, 0x580000C4, 0xD61F0080,
                                                OWN_TREE, asked, BASE))
        (here / "tree").write_bytes(tree)
        self.control = socket.socket(socket.AF_UNIX)
        self.control.bind(str(here / "control"))
        self.control.listen()
        board = [f"file:{here}/serial" if word == "stdio" else word for word in BOARD]
        self.process = subprocess.Popen(
            [*board, "-kernel", str(here / "stub"), "-qmp", f"unix:{here}/control",
             "-device", f"loader,file={image},addr={BASE:#x},force-raw=on",
             "-device", f"loader,file={here}/tree,addr={OWN_TREE:#x},force-raw=on",
             *first, "-device", "virtio-rng-device", *more],
            stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
        began, started = time.monotonic(), None
        self.asleep, self.stream = False, None
        try:
            while self.process.poll() is None and time.monotonic() - began < patience:
                time.sleep(0.05)
                said = self.read(here)
                # A program that was damaged may do anything, and then it is not the firmware's doing.
                if said.rstrip().endswith("starts"):
                    started = started or time.monotonic()
                    if time.monotonic() - started > 5:
                        break
                else:
                    started = None
                if may_sleep and not said and time.monotonic() - began > MUTE and self.sleeps():
                    break
            # How QEMU ended by itself: 0 when the guest powered off, and no other way is good.
            self.status = self.process.poll()
            self.ended = self.status is not None
            if not self.ended and may_sleep:
                self.asleep = self.sleeps()
        finally:
            self.process.kill()
            errors = self.process.communicate()[1]
            self.control.close()
        self.said = self.read(here) + "".join(f"QEMU: {line}\n" for line in errors.splitlines())
        self.left = started is not None

    @staticmethod
    def read(here):
        serial = here / "serial"
        return serial.read_text(errors="replace").replace("\r", "") if serial.exists() else ""

    def sleeps(self):
        """Whether the processor waits for an interrupt that does not come."""
        if self.stream is None:
            self.stream = self.control.accept()[0].makefile("rw")
            self.stream.readline()
        stream = self.stream

        def ask(name, **arguments):
            json.dump({"execute": name, "arguments": arguments}, stream)
            stream.flush()
            for line in stream:
                answer = json.loads(line)
                if "return" in answer or "error" in answer:
                    return answer.get("return")

        ask("qmp_capabilities")
        seen = set()
        for _ in range(5):
            registers = ask("human-monitor-command", **{"command-line": "info registers"})
            at = int(re.search(r"PC=([0-9a-f]+)", registers)[1], 16)
            code = ask("human-monitor-command", **{"command-line": f"xp /1wx {at - 4:#x}"})
            seen.add((at, int(code.split()[-1], 16)))
            time.sleep(0.05)
        return len(seen) == 1 and seen.pop()[1] == WFI


def verdict(machine, size, lies=False):
    """What is wrong with how a run went, or `None`. A device tree may lie about the machine, and
    then loads and stores fail where nothing is."""
    said = machine.said
    if machine.status:
        return f"QEMU itself failed, with status {machine.status}"
    if "panicked" in said or "overflow" in said:
        return "the firmware panics"
    fault = re.search(r"fault: (.*)\n.*firmware's start \+ (0x[0-9a-f]+)", said)
    if fault:
        if int(fault[2], 16) >= size:
            return None if " starts\n" in said else "a jump out of the firmware"
        known = "failed load or store" in fault[1] or "SError" in fault[1]
        return None if lies and known else f"a fault of the firmware: {fault[1]}"
    if not (machine.ended or machine.asleep or machine.left):
        return "it does not come to an end"
    if not lies and outcome(machine) == "silent":
        return "it ends and does not say why"
    return None


def outcome(machine):
    """How it ended, in a word or two."""
    said = machine.said
    for text, name in [("it came back with", "a program ran"), ("\ntried: ", "a program ran"), (" starts\n", "a program was started"),
                       ("cannot start", "refused to start"), ("fault:", "nothing at a stated address"),
                       ("nothing to boot", "nothing to boot")]:
        if text in said:
            return name
    return "asleep" if machine.asleep else "silent"


def with_tree(image, size, seed):
    """A damaged tree."""
    with tempfile.TemporaryDirectory() as directory:
        here = pathlib.Path(directory)
        disk = disk_images.gpt([disk_images.volume(12, 3000, files())])
        machine = Machine(image, here, damaged_tree(seed), attach_volumes(here, [(disk, 512)]), QUIET, True)
        return verdict(machine, size, True), outcome(machine), machine.said


def with_disks(image, size, seed):
    """Damaged disks."""
    with tempfile.TemporaryDirectory() as directory:
        here = pathlib.Path(directory)
        good = tree((HIDDEN, 4096), devices=5, pool=(POOL[0], 300 * 4096))
        machine = Machine(image, here, good, attach_volumes(here, damaged_disks(seed)), PATIENCE)
        return verdict(machine, size), outcome(machine), machine.said


def with_backend(image, size, seed):
    """A disk that lies."""
    contents = disk_images.gpt([disk_images.volume(16, 5000, files())])
    with tempfile.TemporaryDirectory() as directory:
        here = pathlib.Path(directory)
        disk = HostileDisk(here / "disk", contents, seed, POOL)
        good = tree((HIDDEN, 4096), devices=2, pool=POOL)
        machine = Machine(image, here, good, [
            "-object", "memory-backend-memfd,id=ram,size=1G,share=on", "-machine", "memory-backend=ram",
            "-chardev", f"socket,id=d,path={here}/disk", "-device", "vhost-user-blk,chardev=d"], PATIENCE)
        disk.thread.join(5)
        wrong = verdict(machine, size)
        if disk.outside:
            wrong = f"the firmware names memory outside of the pool: {disk.outside}"
        if disk.problem:
            wrong = f"the test's own backend failed: {disk.problem}"
        said = f"{machine.said}{disk.served} requests, {disk.shape}, lies: {disk.lies}\n"
        return wrong, outcome(machine), said


def odd_variables(seed):
    """A disk for variables as somebody might make it who knows the format: with odd variables, or with odd numbers in the
    copies, whose checksums are right. The mark is damaged only now and then."""
    numbers = random.Random(seed)
    everywhere = bytes.fromhex("61dfe48bca93d211aa0d00e098032b8c")
    copies = []
    for number in numbers.sample([0, 1, 2, (1 << 63) - 1, 1 << 63, (1 << 64) - 1], 2):
        variables = [(everywhere, name, numbers.choice([7, 7, 7, 3, 6, 0, 1 << 63 | 7]),
                      numbers.randbytes(numbers.choice([0, 1, 2, 2, 6, 60, 4000])))
                     for name in numbers.sample(["BootNext", "BootOrder", "Boot0000", "Boot0001", "SecureBoot", "SetupMode",
                                                 "BootCurrent", "OsIndicationsSupported", "", "a" * 600], 6)]
        copy = kept_disk.copied(number, variables)
        if numbers.randrange(2):
            words = bytearray(copy[8:])
            for _ in range(numbers.randint(1, 3)):
                at = 8 * numbers.randrange(min(len(words) // 8, 40))
                words[at:at + 8] = struct.pack("<Q", numbers.choice(
                    [0, 1, 7, 8186, 8189, 8192, 1 << 61, 1 << 63, (1 << 64) - 1, numbers.getrandbits(64)]))
            copy = struct.pack("<Q", zlib.crc32(words)) + words
        copies.append(copy)
    disk = kept_disk.saved(*copies)
    return damage(numbers, disk, [(0, 32)]) if numbers.randrange(8) == 0 else disk


def with_variables(image, size, seed):
    """A disk for variables that lies, with odd ones on it. The other disk is good, so the guest must boot."""
    contents = disk_images.gpt([disk_images.volume(12, 3000, files())])
    with tempfile.TemporaryDirectory() as directory:
        here = pathlib.Path(directory)
        disk = HostileDisk(here / "disk", odd_variables(seed), seed, OWN_POOL)
        # There are few requests, so the lies come early, and most of these disks say what they are.
        disk.honest %= 8
        disk.shape = disk.shape if seed % 4 == 0 else {}
        good = tree((HIDDEN, 4096), devices=2, pool=POOL, own={"pools": [OWN_POOL]})
        machine = Machine(image, here, good, attach_volumes(here, [(contents, 512)]), PATIENCE, first=[
            "-object", "memory-backend-memfd,id=ram,size=1G,share=on", "-machine", "memory-backend=ram",
            "-chardev", f"socket,id=d,path={here}/disk", "-device", "vhost-user-blk,chardev=d"])
        disk.thread.join(5)
        wrong = verdict(machine, size)
        if wrong is None and "it came back with" not in machine.said:
            wrong = "the guest does not boot"
        if disk.outside:
            wrong = f"the firmware names memory outside of the pool: {disk.outside}"
        if disk.problem:
            wrong = f"the test's own backend failed: {disk.problem}"
        used = "variables are read" if re.search(r"variables at \S+, ", machine.said) else "variables are not used"
        return wrong, used, f"{machine.said}{disk.served} requests, {disk.shape}, lies: {disk.lies}\n"


def with_saves(image, size, seed):
    """The same disk, on which the test's program saves variables after the end of boot services. The disk may lie from any
    of these saves on."""
    planted, file = saving()
    with tempfile.TemporaryDirectory() as directory:
        here = pathlib.Path(directory)
        disk = HostileDisk(here / "disk", bytes(kept_disk.SIZE), seed, OWN_POOL)
        disk.honest, disk.shape = disk.numbers.randrange(60), {}
        good = tree((HIDDEN, 4096), own={"pools": [OWN_POOL]})
        (here / "guest").write_bytes(struct.pack("<2Q", len(file), 53).ljust(4096, b"\0") + file)
        machine = Machine(planted, here, good, ["-device", f"loader,file={here}/guest,addr={PROGRAM:#x},force-raw=on"],
                          PATIENCE, asked=PROGRAM | 1, first=[
            "-object", "memory-backend-memfd,id=ram,size=1G,share=on", "-machine", "memory-backend=ram",
            "-chardev", f"socket,id=d,path={here}/disk", "-device", "vhost-user-blk,chardev=d"])
        disk.thread.join(5)
        wrong = verdict(machine, struct.unpack_from("<Q", planted.read_bytes(), 16)[0])
        if wrong is None and not re.search(r"\ntried: \d+ checks, 0 failed", machine.said):
            wrong = "a check failed, or the program did not come to its end"
        if disk.outside:
            wrong = f"the runtime part names memory outside of the pool: {disk.outside}"
        if disk.problem:
            wrong = f"the test's own backend failed: {disk.problem}"
        saves = re.search(r"(\d) saves at the end", machine.said)
        way = {"0": "no save", "8": "every save"}.get(saves and saves[1], "some saves")
        return wrong, way, f"{machine.said}{disk.served} requests, lies: {disk.lies}\n"


@functools.lru_cache
def saving():
    """The image that starts a program from memory, and the program of the tests."""
    return firmware("planted-faults")[1], test_program().read_bytes()


# Each kind, how many seeds it has, and what has to come of some of them, so that the damage is
# neither too much nor too little to say anything.
KINDS = [
    ("damaged device trees", with_tree, 160, {"a program ran", "refused to start", "nothing to boot"}),
    ("damaged disks", with_disks, 160, {"a program ran", "nothing to boot"}),
    ("a disk that lies", with_backend, 400, {"a program ran", "nothing to boot"}),
    ("a disk for variables that lies", with_variables, 200, {"variables are read", "variables are not used"}),
    ("a disk that lies to an operating system", with_saves, 200, {"no save", "some saves", "every save"}),
]


def main():
    words, only = sys.argv[1:], None
    if words[:1] == ["--seed"]:
        only, words = int(words[1]), words[2:]
    elf, image = firmware()
    size = struct.unpack_from("<Q", image.read_bytes(), 16)[0]
    # By itself this image starts nothing.
    secured = image.with_name("image-secured")
    secured.write_bytes(secure_boot.filled(image.read_bytes(), secure_boot.listed([]), KEYS[0][32:]))
    images = [image, secured]
    saving()
    failed = kinds = 0
    for name, test, count, wanted in KINDS:
        if words and not any(word in name for word in words):
            continue
        kinds += 1
        began, ways, wrong = time.monotonic(), collections.Counter(), 0
        seeds = range(count) if only is None else [only]
        with ThreadPoolExecutor(max_workers=4) as pool:
            for seed, (problem, way, said) in zip(seeds, pool.map(lambda seed: test(images[seed % 2], size, seed), seeds)):
                ways[way] += 1
                if problem or only is not None:
                    wrong += bool(problem)
                    print(f"{'FAILED' if problem else 'ok    '}  {name}, seed {seed}: {problem}\n{said[-3000:]}")
        missing = wanted - set(ways) if only is None else set()
        if missing:
            print(f"FAILED  {name}: none of them ends with {missing}")
        failed += bool(wrong or missing)
        print(f"{'FAILED' if wrong or missing else 'ok    '}  {name}: {len(seeds)} runs, {dict(ways)}, "
              f"{time.monotonic() - began:.0f} seconds")
    print(f"hostile input: {kinds - failed} of {kinds} kinds passed")
    return 1 if failed or not kinds else 0


if __name__ == "__main__":
    sys.exit(main())
