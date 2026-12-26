#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Builds a QEMU whose virtio devices reach one range of RAM and nothing else, as a device of Odo's
does. It is QEMU 8.2.2, as Ubuntu 24.04 has it, with a few lines more. Prints where it is.

`-global virtio-mmio.dma-start=` and `-global virtio-mmio.dma-size=` give the range, and the devices
need `iommu_platform=on`. A device that is given another address stops, and QEMU says so."""

import hashlib
import os
import pathlib
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request

from rust_tools import RUST

SOURCE = "http://archive.ubuntu.com/ubuntu/pool/main/q/qemu/qemu_8.2.2+ds.orig.tar.xz"
DIGEST = "5e692dd20950a819ff6550cd3974e00319a93f47c0a15f808c58df1a9e4d2478"
SIZE = 39_678_456

HEADER, TRANSPORT = "include/hw/virtio/virtio-mmio.h", "hw/virtio/virtio-mmio.c"
# What is put after a line that is in a file once.
MORE = [
    (HEADER, "    VirtIOMMIOQueue vqs[VIRTIO_QUEUE_MAX];\n", """\
    uint64_t dma_start, dma_size;
    MemoryRegion dma_all, dma_range;
    AddressSpace dma_as;
"""),
    (TRANSPORT, '#include "hw/virtio/virtio-mmio.h"\n', '#include "exec/address-spaces.h"\n'),
    (TRANSPORT, "/* virtio-mmio device */\n", """\
static AddressSpace *virtio_mmio_get_dma_as(DeviceState *d)
{
    VirtIOMMIOProxy *proxy = VIRTIO_MMIO(d);

    return proxy->dma_size ? &proxy->dma_as : &address_space_memory;
}
"""),
    (TRANSPORT, "static Property virtio_mmio_properties[] = {\n", """\
    DEFINE_PROP_UINT64("dma-start", VirtIOMMIOProxy, dma_start, 0),
    DEFINE_PROP_UINT64("dma-size", VirtIOMMIOProxy, dma_size, 0),
"""),
    (TRANSPORT, "    sysbus_init_mmio(sbd, &proxy->iomem);\n", """\
    if (proxy->dma_size) {
        /* Nothing is behind the other addresses, so an access there fails. */
        memory_region_init(&proxy->dma_all, OBJECT(d), "dma", UINT64_MAX);
        memory_region_init_alias(&proxy->dma_range, OBJECT(d), "dma-range", get_system_memory(),
                                 proxy->dma_start, proxy->dma_size);
        memory_region_add_subregion(&proxy->dma_all, proxy->dma_start, &proxy->dma_range);
        address_space_init(&proxy->dma_as, &proxy->dma_all, "virtio-mmio-dma");
    }
"""),
    (TRANSPORT, "    k->pre_plugged = virtio_mmio_pre_plugged;\n",
     "    k->get_dma_as = virtio_mmio_get_dma_as;\n"),
    # Ubuntu's archive leaves out the firmware images that QEMU can install.
    ("meson.build", "    unpack_edk2_blobs = bzip2.found()\n", "    unpack_edk2_blobs = false\n"),
]
# The machine and the devices that the tests use. The rest would only take time to build.
DEVICES = "".join(f"CONFIG_{name}=y\n" for name in
                  ["ARM_VIRT", "GENERIC_LOADER", "VIRTIO_BLK", "VIRTIO_SERIAL", "VIRTIO_RNG"])
OPTIONS = ["--python=/usr/bin/python3", "--target-list=aarch64-softmmu", "--without-default-features",
           "--without-default-devices", "--with-devices-aarch64=tests", "--enable-tcg", "--enable-fdt=system",
           "--disable-install-blobs", "--disable-werror"]
NAME = "qemu-system-aarch64"


def source():
    """The archive of QEMU's source, from the network."""
    with urllib.request.urlopen(SOURCE, timeout=60) as answer:
        data = answer.read(SIZE + 1)
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError(f"{SOURCE} is not the archive that it was")
    return data


def change(tree):
    """Puts our lines in."""
    for name, line, more in MORE:
        text = (tree / name).read_text()
        if text.count(line) != 1:
            raise ValueError(f"{name} does not have this once: {line}")
        (tree / name).write_text(text.replace(line, line + more))
    (tree / "configs/devices/aarch64-softmmu/tests.mak").write_text(DEVICES)


def program():
    """The path of the program. It is built if this file has changed since."""
    kept = RUST / "target/qemu" / hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest() / NAME
    if kept.exists():
        return kept
    kept.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as directory:
        here = pathlib.Path(directory)
        (here / "source.tar.xz").write_bytes(source())
        with tarfile.open(here / "source.tar.xz") as archive:
            archive.extractall(here, filter="data")
        change(here / "qemu-8.2.2")
        (here / "build").mkdir()
        # QEMU finds its Meson beside the system's own Python.
        system = {**os.environ, "PATH": f"/usr/bin:{os.environ['PATH']}"}
        for command in [["../qemu-8.2.2/configure", *OPTIONS], ["ninja", NAME]]:
            done = subprocess.run(command, cwd=here / "build", env=system, stdin=subprocess.DEVNULL,
                                  capture_output=True, text=True)
            if done.returncode != 0:
                raise ValueError(f"{command[0]} failed:\n{done.stdout[-4000:]}{done.stderr[-4000:]}")
        # Of our own, since others may build the same.
        part = kept.with_suffix(f".{os.getpid()}")
        shutil.copy2(here / "build" / NAME, part)
        part.rename(kept)
    return kept


if __name__ == "__main__":
    sys.exit(print(program()))
