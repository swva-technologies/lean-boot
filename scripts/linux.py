# SPDX-License-Identifier: MIT
"""The Linux systems that the firmware boots in tests: the kernels of a release of Ubuntu and of one of
Debian, which are downloaded and checked, and one small program of ours as their first."""

import dataclasses
import gzip
import hashlib
import io
import lzma
import struct
import subprocess
import tarfile
import urllib.request

from rust_tools import RUST, build


@dataclasses.dataclass(frozen=True)
class Package:
    """A package with a kernel: where it is, its SHA-256, its size, and its files that are wanted, the kernel first."""
    source: str
    digest: str
    size: int
    members: tuple


# The kernel as it was released with Ubuntu 24.04. It never changes there.
UBUNTU = Package(
    "https://ports.ubuntu.com/ubuntu-ports/pool/main/l/linux-signed/"
    "linux-image-6.8.0-31-generic_6.8.0-31.31_arm64.deb",
    "7d0168a6ea0ebc7263fed3cce3dc45153ddd4e0e4a4b2737f74f0bd72cbaa292", 17_910_700,
    ("./boot/vmlinuz-6.8.0-31-generic",))
# One of Debian 13, which can hibernate, as Ubuntu's cannot. What is in this archive stays.
RELEASE = "6.12.107+deb13-cloud-arm64"
DRIVERS = f"./usr/lib/modules/{RELEASE}/kernel"
DEBIAN = Package(
    "https://snapshot.debian.org/archive/debian/20260915T000000Z/pool/main/l/linux/"
    "linux-image-6.12.107%2Bdeb13-cloud-arm64-unsigned_6.12.107-1_arm64.deb",
    "26e8cba299e701c5e7d0d35ffabf83cf8e315e594a834a3b8832e03a0f9787cf", 28_100_216,
    (f"./boot/vmlinuz-{RELEASE}", f"{DRIVERS}/drivers/virtio/virtio_mmio.ko.xz",
     f"{DRIVERS}/drivers/block/virtio_blk.ko.xz", f"{DRIVERS}/fs/efivarfs/efivarfs.ko.xz"))


def fetched(package):
    """The package, from the place where it is kept, or else from the network."""
    kept = RUST / "target" / f"{package.digest}.deb"
    data = kept.read_bytes() if kept.exists() else b""
    if hashlib.sha256(data).hexdigest() != package.digest:
        with urllib.request.urlopen(package.source, timeout=60) as answer:
            data = answer.read(package.size + 1)
        if hashlib.sha256(data).hexdigest() != package.digest:
            raise ValueError(f"{package.source} is not the package that it was")
        kept.parent.mkdir(exist_ok=True)
        kept.write_bytes(data)
    return data


def unpacked(name, data):
    """A file of a package as Linux or the firmware takes it."""
    if name.endswith(".xz"):
        return lzma.decompress(data)
    return gzip.decompress(data) if data.startswith(b"\x1f\x8b") else data


def files(package):
    """The files of the package that are wanted."""
    data, at = fetched(package), 8
    # The package is an archive of `ar`, whose members have headers of 60 bytes.
    while at < len(data):
        name, size = data[at:at + 16].strip(), int(data[at + 48:at + 58])
        packed = data[at + 60:at + 60 + size]
        if name.startswith(b"data.tar"):
            if name.endswith(b".zst"):
                packed = subprocess.run(["zstd", "-dc"], input=packed, capture_output=True, check=True).stdout
            with tarfile.open(fileobj=io.BytesIO(packed)) as archive:
                return [unpacked(member, archive.extractfile(member).read()) for member in package.members]
        at += 60 + size + size % 2
    raise ValueError("the package has no files")


def system(package):
    """What a disk has for Linux: the kernel, which is a UEFI program, and the first file system."""
    kernel, *drivers = files(package)
    names = [member.split("/")[-1].removesuffix(".xz").encode() for member in package.members[1:]]
    return {"linux.efi": kernel, "init.cpio": first_files(zip(names, drivers))}


def empty_swap(size):
    """What a disk or a file of this size begins with if Linux is to put memory there."""
    page = 4096
    head = bytes(1024) + struct.pack("<3I", 1, size // page - 1, 0)
    return head.ljust(page - 10, b"\0") + b"SWAPSPACE2"


def first_files(drivers):
    """The first file system, which has our program as `/init` and these drivers, as an archive of `cpio`."""
    program = (build("init", "-p", "lean-boot-init") / "lean-boot-init").read_bytes()
    archive = b""
    for number, (name, mode, data) in enumerate([
            (b"init", 0o100755, program), *((name, 0o100644, data) for name, data in drivers), (b"TRAILER!!!", 0, b"")], 1):
        fields = [number, mode, 0, 0, 1, 0, len(data), 0, 0, 0, 0, len(name) + 1, 0]
        head = b"070701" + b"".join(b"%08X" % field for field in fields) + name + b"\0"
        archive += head + bytes(-len(head) % 4) + data + bytes(-len(data) % 4)
    return archive + bytes(-len(archive) % 512)
