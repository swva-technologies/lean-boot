#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Boots the disk images of distributions, as they were released, up to a login prompt. With words,
it boots only those whose names hold one of them. With `--confined`, it boots them on a machine that is
closer to Odo's: its devices reach one area of RAM and nothing else, the device tree says so, and the
interrupts of the devices are by level. The firmware there has Secure Boot, with a list of one hash.
Without `--confined`, there is a disk for variables. The distribution makes a boot option of its own and puts it first,
as an administrator does, and is started again, and then the firmware has to follow that order."""

import dataclasses
import hashlib
import json
import os
import pathlib
import re
import struct
import subprocess
import sys
import tempfile
import time
import urllib.request

import device_tree
import disk_images
import kept_disk
import qemu_tree
import refusing_qemu
import secure_boot
from device_tree import Node, cells, wide
from rust_tools import RUST, firmware
from test_firmware import ALLOWED, KEYS, QEMU, RAM, allowed_later

# How long a distribution may take, in seconds. An emulated machine is slow.
PATIENCE = 900
MEBIBYTE = 1 << 20
MACHINE = [*QEMU, "-M", "virt,gic-version=2", "-smp", "2", "-m", "2G", "-no-reboot",
           "-global", "virtio-mmio.force-legacy=false"]
# What the devices reach, as Odo plans it: a restricted pool for a kernel that supports one, or else a
# window, where the kernel puts its own bounce buffer. The tree and the firmware are above them.
POOL, WINDOW = (RAM, 64 * MEBIBYTE), (RAM, 70 * MEBIBYTE)
TREE_AT = 0x4700_0000
BASE = 0x4900_0000
HANDLE = 0x7001


@dataclasses.dataclass(frozen=True)
class Release:
    """A disk image: where it is, its SHA-256, the hash of its `BOOTAA64.EFI`, as the firmware prints it,
    the area for its devices on a machine that confines them, and what must be printed on the way to its
    prompt."""
    name: str
    source: str
    digest: str
    program: str
    area: tuple
    wanted: tuple

    def file(self):
        """The image, from the place where it is kept, or else from the network."""
        return fetch(self.source, self.digest)


# Shim leaves its table for the kernel, and GRUB puts the name of the kernel into its command line.
WANTED = (r"\\EFI\\BOOT\\BOOTAA64\.EFI starts", r"efi: EFI v2\.11 by lean-boot", r"MOKvar=",
          r"command line: BOOT_IMAGE=", r" login: ")
# What Linux says when it finds that Secure Boot is on.
SECURED = r"[Ss]ecure boot enabled"
# What a distribution does at every start, by its `cloud-init`: at the first it makes an option for its own boot loader
# and puts it first, as `efibootmgr` does, which is not in all of them. Then it says what it reads.
# Both consoles are told, since a distribution uses only one of them.
OPTION = "0A0A"
SCRIPT = f"""
import glob, os, struct, subprocess, uuid
def place(name): return f"/sys/firmware/efi/efivars/{{name}}-8be4df61-93ca-11d2-aa0d-00e098032b8c"
def value(name): return open(place(name), "rb").read()[4:] if os.path.exists(place(name)) else b""
def order(): return ",".join("%04X" % number for number, in struct.iter_unpack("<H", value("BootOrder")))
def put(name, data):
    with open(place(name), "wb", buffering=0) as file: file.write(struct.pack("<I", 7) + data)
said = ""
if not value("Boot{OPTION}"):
    names = subprocess.check_output(["lsblk", "-nro", "NAME,PARTTYPE,PARTUUID"], text=True).split("\\n")
    [(name, _, own)] = [line.split() for line in names if "c12a7328-f81f-11d2-ba4b-00a0c93ec93b" in line]
    number, start, size = (int(open(f"/sys/class/block/{{name}}/{{what}}").read()) for what in ("partition", "start", "size"))
    file = glob.glob("/boot/efi/EFI/*/shimaa64.efi")[0].removeprefix("/boot/efi").replace("/", "\\\\")
    text = file.encode("utf-16le") + bytes(2)
    path = struct.pack("<BBHIQQ16sBB", 4, 1, 42, number, start, size, uuid.UUID(own).bytes_le, 2, 2)
    path += struct.pack("<BBH", 4, 4, 4 + len(text)) + text + bytes([127, 255, 4, 0])
    put("Boot{OPTION}", struct.pack("<IH", 1, len(path)) + "set by Linux".encode("utf-16le") + bytes(2) + path)
    put("BootOrder", bytes.fromhex("{OPTION}") + value("BootOrder"))
    said = f"option for {{file}} made, "
current = value("BootCurrent")[::-1].hex().upper() or "the program for removable disks"
for console in "/dev/ttyAMA0", "/dev/hvc0":
    with open(console, "w") as file: print(f"\\n{{said}}started by {{current}}, the order is {{order()}}.", file=file)
"""
FIRST = rf"option for \\EFI\\\w+\\shimaa64\.efi made, started by [\w ]+, the order is {OPTION}[,.]"
SECOND = rf"\nstarted by {OPTION}, the order is {OPTION}[,.]"
# What is in these directories never changes, and they are kept for years.
RELEASES = [
    Release("Debian 13", "https://cloud.debian.org/images/cloud/trixie/20261217-2695/"
            "debian-13-generic-arm64-20261217-2695.qcow2",
            "0ed8a8ff784d9757c02a34b0208248996b4732fa3e63708c6a0f2bf17734f1eb",
            "1305814eb51c89920a7e3929a2a233a66fb1f780d4818f87aa0650a70bd753dc", WINDOW, WANTED),
    Release("Ubuntu 24.04", "https://cloud-images.ubuntu.com/minimal/releases/noble/release-20261211/"
            "ubuntu-24.04-minimal-cloudimg-arm64.img",
            "7796da5675bf13d2a9b7308b51b655433c4d405b5740994c75bab60ecb72b200",
            "9fb0e9b7570f5f2304b4668063e8cfc811fa6cc50c1226a5f9ac7f708d35fea9", POOL, WANTED),
    Release("Fedora 45", "https://dl.fedoraproject.org/pub/fedora/linux/releases/45/Cloud/aarch64/images/"
            "Fedora-Cloud-Base-Generic-45-1.4.aarch64.qcow2",
            "1632acc8bc14d45b6c9596a0acc71b070d3748d1abdcf1a519be5c983bb0286c",
            "b133efe85567e402e1aae1fd5ac11ec2f74d82bd4cacbd1a860522092b5b11cb", WINDOW, WANTED),
]


def allowing(image, program, here):
    """A copy of the image with Secure Boot, which is the same for every program, and what QEMU needs for a disk with
    a signed list. By itself the image starts nothing, and with the list the program with this hash."""
    made, disk = here / "image", here / "list"
    made.write_bytes(secure_boot.filled(image.read_bytes(), secure_boot.listed([]), KEYS[0][32:], 1))
    volume = disk_images.volume(12, 3000, {ALLOWED: allowed_later(1, bytes.fromhex(program))})
    disk.write_bytes(disk_images.gpt([volume]))
    return made, ["-drive", f"if=none,id=l,file={disk},format=raw", "-device", "virtio-blk-device,drive=l"]


def fetch(source, digest):
    """A file with this SHA-256, from the place where it is kept, or else from the network."""
    kept = RUST / "target/images" / digest
    if not kept.exists():
        kept.parent.mkdir(parents=True, exist_ok=True)
        # Of our own, since others may fetch the same.
        part = kept.with_suffix(f".{os.getpid()}")
        with urllib.request.urlopen(source, timeout=60) as answer, part.open("wb") as file:
            while data := answer.read(MEBIBYTE):
                file.write(data)
        part.rename(kept)
    with kept.open("rb") as file:
        if hashlib.file_digest(file, "sha256").hexdigest() != digest:
            kept.unlink()
            raise ValueError(f"{source} is not the file that it was")
    return kept


def tree(machine, here, area):
    """QEMU's own tree for a machine, with its virtio lines by level, and with the pool or the window for
    the devices. Without an area, only the lines change."""
    file = here / "qemu.dtb"
    subprocess.run([*machine, "-machine", f"dumpdtb={file}"], check=True, capture_output=True)
    root = device_tree.read(file.read_bytes())
    devices = [node for node in root.children if node.name.startswith("virtio_mmio@")]
    if not devices:
        raise ValueError("QEMU's tree has no virtio devices")
    names = {None: {}, POOL: {"memory-region": cells(HANDLE)},
             WINDOW: {"interconnects": cells(HANDLE), "interconnect-names": b"dma-mem\0"}}[area]
    for node in devices:
        kind, number, _ = struct.unpack(">3I", node.properties["interrupts"])
        node.properties |= {"interrupts": cells(kind, number, 4), **names}
    if not area:
        return device_tree.write(root)
    two = {"#address-cells": cells(2), "#size-cells": cells(2), "ranges": b""}
    if area == POOL:
        root.children.append(Node("reserved-memory", two, [Node(f"pool@{POOL[0]:x}", {
            "compatible": b"restricted-dma-pool\0", "reg": wide(*POOL), "phandle": cells(HANDLE)})]))
        return device_tree.write(root)
    # The reservation block has the window, and Linux is to take its contiguous memory elsewhere.
    above = sum(WINDOW)
    root.children += [
        Node("dma-window", {**two, "compatible": b"simple-bus\0", "phandle": cells(HANDLE),
                            "#interconnect-cells": cells(0), "dma-ranges": wide(WINDOW[0], *WINDOW)}),
        Node("reserved-memory", two, [Node("linux,cma", {
            "compatible": b"shared-dma-pool\0", "reusable": b"", "linux,cma-default": b"",
            "size": wide(32 * MEBIBYTE), "alignment": wide(4 * MEBIBYTE),
            "alloc-ranges": wide(above, RAM + (1 << 30) - above)})])]
    return device_tree.write(root, [WINDOW])


def confined(image, here, options, reach, area):
    """The command for a machine whose devices reach one area and nothing else. The tree names an area, or none."""
    machine = [str(refusing_qemu.program()), *MACHINE[1:], *options,
               "-global", f"virtio-mmio.dma-start={reach[0]}", "-global", f"virtio-mmio.dma-size={reach[1]}",
               "-global", "virtio-device.iommu_platform=on", "-d", "guest_errors"]
    return started(machine, image, here, tree(machine, here, area))


def started(machine, image, here, blob):
    """The command for a machine with this tree. A stub jumps to the firmware, with the address of the tree in `x0`."""
    # ldr x0, 1f; ldr x1, 2f; ldr x4, 3f; br x4; 1: 2: 3:
    code = [0x58000080, 0x580000a1, 0x580000c4, 0xd61f0080]
    (here / "stub").write_bytes(struct.pack("<4I3Q", *code, TREE_AT, 0, BASE))
    (here / "tree").write_bytes(blob)
    return [*machine, "-kernel", str(here / "stub"),
            "-device", f"loader,file={image},addr={BASE:#x},force-raw=on",
            "-device", f"loader,file={here}/tree,addr={TREE_AT:#x},force-raw=on"]


def keeping(image, here, options, kept):
    """The command for a machine whose first device is a disk for variables, in this file, and which has one with the
    script for the distribution."""
    user = "#cloud-config\n" + json.dumps({"bootcmd": [["python3", "-c", SCRIPT]]})
    seed = disk_images.volume(12, 3000, {"meta-data": b"instance-id: lean-boot\n", "user-data": user.encode()},
                              label=b"CIDATA     ")
    (here / "seed").write_bytes(seed)
    machine = [*MACHINE, "-drive", f"if=none,id=k,file={kept},format=raw", "-device", "virtio-blk-device,drive=k",
               *options, "-drive", f"if=none,id=s,file={here}/seed,format=raw,read-only=on",
               "-device", "virtio-blk-device,drive=s",
               # A network that leads nowhere, since some wait two minutes for one.
               "-netdev", "user,id=n,restrict=on", "-device", "virtio-net-device,netdev=n"]
    root = qemu_tree.read(machine, here)
    qemu_tree.keep(root, kept_disk.POOL)
    return started(machine, image, here, device_tree.write(root))


def boot(image, disk, wanted, reach=None, area=None, program=None, kept=None):
    """Boots a disk, whose file stays as it is, until all that is wanted was printed. Gives what is
    missing, what came out of both consoles and of QEMU itself, and the seconds it took. The devices
    reach all of RAM or what is given, and the tree names the area that is given. With the hash of a program,
    the firmware starts no other, and learns of it from a signed list. With a file for variables, the
    firmware keeps them there."""
    with tempfile.TemporaryDirectory() as directory:
        here = pathlib.Path(directory)
        options = ["-serial", f"file:{here}/serial", "-chardev", f"file,id=c,path={here}/console",
                   "-device", "virtio-serial-device", "-device", "virtconsole,chardev=c", "-device", "virtio-rng-device",
                   "-drive", f"if=none,id=d,file={disk},format=qcow2,snapshot=on",
                   "-device", "virtio-blk-device,drive=d"]
        if program:
            image, more = allowing(image, program, here)
            options += more
        if kept:
            command = keeping(image, here, options, kept)
        elif reach is None:
            command = [*MACHINE, *options, "-kernel", str(image)]
        else:
            command = confined(image, here, options, reach, area)
        began = time.monotonic()
        with (here / "errors").open("w") as errors:
            machine = subprocess.Popen(command, stdin=subprocess.DEVNULL, stderr=errors)
        try:
            while True:
                ended = machine.poll() is not None or time.monotonic() - began > PATIENCE
                said = [(here / name).read_text(errors="replace") if (here / name).exists() else ""
                        for name in ("serial", "console", "errors")]
                missing = [text for text in wanted if not any(re.search(text, one) for one in said)]
                if ended or not missing or "nothing to boot" in said[0]:
                    return missing, said, time.monotonic() - began
                time.sleep(1)
        finally:
            machine.kill()
            machine.wait()


def main():
    words = [word for word in sys.argv[1:] if word != "--confined"]
    confine = "--confined" in sys.argv[1:]
    listed = [r for r in RELEASES if not words or any(word in r.name for word in words)]
    _, image = firmware()
    failed = 0 if listed else 1
    tests = len(listed)
    if confine and listed:
        # If the tree names no area, the devices have to refuse what the firmware gives them.
        tests += 1
        missing, said, _ = boot(image, listed[0].file(), ["nothing to boot"], WINDOW)
        refused = not missing and "Invalid read at addr" in said[2]
        failed += not refused
        print("ok      the devices refuse other addresses" if refused else f"FAILED  nothing is refused: {said}")
    for release in listed:
        if confine:
            # The boot loader and Linux see Secure Boot in the variables.
            starts = [([*release.wanted, SECURED], (release.area, release.area, release.program))]
        else:
            starts = [([*release.wanted, FIRST], ()), ([r"\\shimaa64\.efi starts", *release.wanted[1:], SECOND], ())]
        with tempfile.TemporaryDirectory() as directory:
            kept = None if confine else pathlib.Path(directory) / "variables"
            if kept:
                kept.write_bytes(bytes(kept_disk.SIZE))
            for wanted, how in starts:
                missing, said, seconds = boot(image, release.file(), wanted, *how, kept=kept)
                # QEMU says nothing, unless a device was given an address that it cannot reach.
                if said[2]:
                    missing = [*missing, "silence of QEMU"]
                if missing:
                    break
                print(f"        {release.name} asks for a login after {seconds:.0f} seconds")
        failed += bool(missing)
        if missing:
            for name, text in zip(["debug console", "console", "QEMU"], said):
                print(f"{release.name}, {name}:\n{text[:4000]}\n...\n{text[-4000:]}")
            print(f"FAILED  {release.name}: no {missing}")
        else:
            print(f"ok      {release.name}" + ("" if confine else ", and it is started by the option that it made"))
    print(f"distributions: {tests - failed} of {tests} passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
