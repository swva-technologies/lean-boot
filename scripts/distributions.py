#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Boots the disk images of distributions, as they were released, up to a login prompt. With words,
it boots only those whose names hold one of them."""

import dataclasses
import hashlib
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time
import urllib.request

from rust_tools import RUST, firmware
from test_firmware import QEMU

# How long a distribution may take, in seconds. An emulated machine is slow.
PATIENCE = 900
MEBIBYTE = 1 << 20
MACHINE = [*QEMU, "-M", "virt,gic-version=2", "-smp", "2", "-m", "2G", "-no-reboot",
           "-global", "virtio-mmio.force-legacy=false"]


@dataclasses.dataclass(frozen=True)
class Release:
    """A disk image: where it is, its SHA-256, and what must be printed on the way to its prompt."""
    name: str
    source: str
    digest: str
    wanted: tuple


# Shim leaves its table for the kernel, and GRUB puts the name of the kernel into its command line.
WANTED = (r"\\EFI\\BOOT\\BOOTAA64\.EFI starts", r"efi: EFI v2\.11 by lean-boot", r"MOKvar=",
          r"command line: BOOT_IMAGE=")
# What is in these directories never changes, and they are kept for years.
RELEASES = [
    Release("Debian 13", "https://cloud.debian.org/images/cloud/trixie/20261217-2695/"
            "debian-13-generic-arm64-20261217-2695.qcow2",
            "0ed8a8ff784d9757c02a34b0208248996b4732fa3e63708c6a0f2bf17734f1eb", (*WANTED, r" login: ")),
    Release("Ubuntu 24.04", "https://cloud-images.ubuntu.com/minimal/releases/noble/release-20261211/"
            "ubuntu-24.04-minimal-cloudimg-arm64.img",
            "7796da5675bf13d2a9b7308b51b655433c4d405b5740994c75bab60ecb72b200",
            (*WANTED, r" login: ")),
    Release("Fedora 45", "https://dl.fedoraproject.org/pub/fedora/linux/releases/45/Cloud/aarch64/images/"
            "Fedora-Cloud-Base-Generic-45-1.4.aarch64.qcow2",
            "1632acc8bc14d45b6c9596a0acc71b070d3748d1abdcf1a519be5c983bb0286c", (*WANTED, r" login: ")),
]


def fetch(release):
    """The file of an image, from the place where it is kept, or else from the network."""
    kept = RUST / "target/images" / release.digest
    if not kept.exists():
        kept.parent.mkdir(parents=True, exist_ok=True)
        # Of our own, since others may fetch the same.
        part = kept.with_suffix(f".{os.getpid()}")
        with urllib.request.urlopen(release.source, timeout=60) as answer, part.open("wb") as file:
            while data := answer.read(MEBIBYTE):
                file.write(data)
        part.rename(kept)
    with kept.open("rb") as file:
        if hashlib.file_digest(file, "sha256").hexdigest() != release.digest:
            kept.unlink()
            raise ValueError(f"{release.source} is not the image that it was")
    return kept


def boot(image, disk, wanted):
    """Boots a disk, whose file stays as it is, until all that is wanted was printed. Gives what is
    missing, what came out of both consoles, and the seconds it took."""
    with tempfile.TemporaryDirectory() as directory:
        here = pathlib.Path(directory)
        options = ["-kernel", str(image), "-serial", f"file:{here}/serial",
                   "-chardev", f"file,id=c,path={here}/console", "-device", "virtio-serial-device",
                   "-device", "virtconsole,chardev=c", "-device", "virtio-rng-device",
                   "-drive", f"if=none,id=d,file={disk},format=qcow2,snapshot=on",
                   "-device", "virtio-blk-device,drive=d"]
        began = time.monotonic()
        machine = subprocess.Popen([*MACHINE, *options], stdin=subprocess.DEVNULL)
        try:
            while True:
                ended = machine.poll() is not None or time.monotonic() - began > PATIENCE
                said = [(here / name).read_text(errors="replace") if (here / name).exists() else ""
                        for name in ("serial", "console")]
                missing = [text for text in wanted if not any(re.search(text, one) for one in said)]
                if ended or not missing:
                    return missing, said, time.monotonic() - began
                time.sleep(1)
        finally:
            machine.kill()
            machine.wait()


def main():
    words = sys.argv[1:]
    listed = [r for r in RELEASES if not words or any(word in r.name for word in words)]
    _, image = firmware()
    failed = 0 if listed else 1
    for release in listed:
        missing, said, seconds = boot(image, fetch(release), release.wanted)
        failed += bool(missing)
        if missing:
            for name, text in zip(["debug console", "console"], said):
                print(f"{release.name}, {name}:\n{text[:4000]}\n...\n{text[-4000:]}")
            print(f"FAILED  {release.name}: no {missing}")
        else:
            print(f"ok      {release.name} asks for a login after {seconds:.0f} seconds")
    print(f"distributions: {len(listed) - failed} of {len(listed)} boot")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
