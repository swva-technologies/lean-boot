# SPDX-License-Identifier: MIT
"""The Linux system that the firmware boots in a test: the kernel of a release of Ubuntu, which is
downloaded and checked, and one small program of ours as its first."""

import gzip
import hashlib
import io
import subprocess
import tarfile
import urllib.request

from rust_tools import RUST, build

# The kernel as it was released with Ubuntu 24.04. It never changes there.
SOURCE = ("https://ports.ubuntu.com/ubuntu-ports/pool/main/l/linux-signed/"
          "linux-image-6.8.0-31-generic_6.8.0-31.31_arm64.deb")
DIGEST = "7d0168a6ea0ebc7263fed3cce3dc45153ddd4e0e4a4b2737f74f0bd72cbaa292"
SIZE = 17_910_700
MEMBER = "./boot/vmlinuz-6.8.0-31-generic"


def package():
    """The package, from the place where it is kept, or else from the network."""
    kept = RUST / "target" / f"{DIGEST}.deb"
    data = kept.read_bytes() if kept.exists() else b""
    if hashlib.sha256(data).hexdigest() != DIGEST:
        with urllib.request.urlopen(SOURCE, timeout=60) as answer:
            data = answer.read(SIZE + 1)
        if hashlib.sha256(data).hexdigest() != DIGEST:
            raise ValueError(f"{SOURCE} is not the kernel that it was")
        kept.parent.mkdir(exist_ok=True)
        kept.write_bytes(data)
    return data


def kernel():
    """The kernel, which is a UEFI program."""
    data, at = package(), 8
    # The package is an archive of `ar`, whose members have headers of 60 bytes.
    while at < len(data):
        name, size = data[at:at + 16].strip(), int(data[at + 48:at + 58])
        if name == b"data.tar.zst":
            packed = data[at + 60:at + 60 + size]
            files = subprocess.run(["zstd", "-dc"], input=packed, capture_output=True, check=True)
            with tarfile.open(fileobj=io.BytesIO(files.stdout)) as archive:
                return gzip.decompress(archive.extractfile(MEMBER).read())
        at += 60 + size + size % 2
    raise ValueError("the package has no files")


def first_files():
    """The first file system, which has our program as `/init`, as an archive of `cpio`."""
    program = (build("init", "-p", "lean-boot-init") / "lean-boot-init").read_bytes()
    archive = b""
    for number, (name, mode, data) in enumerate([
            (b"init", 0o100755, program), (b"TRAILER!!!", 0, b"")], 1):
        fields = [number, mode, 0, 0, 1, 0, len(data), 0, 0, 0, 0, len(name) + 1, 0]
        head = b"070701" + b"".join(b"%08X" % field for field in fields) + name + b"\0"
        archive += head + bytes(-len(head) % 4) + data + bytes(-len(data) % 4)
    return archive + bytes(-len(archive) % 512)
