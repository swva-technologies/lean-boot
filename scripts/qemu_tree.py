# SPDX-License-Identifier: MIT
"""QEMU's own device tree for a machine, and what a monitor adds to it for the disk that keeps variables."""

import subprocess

import device_tree
from device_tree import Node, cells, wide

# The first virtio device of a command line is here.
FIRST = 0xA00_3E00
HANDLE = 0x7002


def read(machine, here):
    """The tree of the machine with this command line, in a directory for files."""
    file = here / "qemu.dtb"
    subprocess.run([*machine, "-machine", f"dumpdtb={file}"], check=True, capture_output=True)
    return device_tree.read(file.read_bytes())


def reserved(root):
    """The node for reserved memory, which is made if there is none."""
    for node in root.children:
        if node.name == "reserved-memory":
            return node
    root.children.append(Node("reserved-memory", {
        "#address-cells": cells(2), "#size-cells": cells(2), "ranges": b""}, []))
    return root.children[-1]


def keep(root, pool):
    """Keeps the first device for the firmware, with a pool of its own."""
    [node] = [node for node in root.children if node.name == f"virtio_mmio@{FIRST:x}"]
    node.properties |= {"status": b"reserved\0", "memory-region": cells(HANDLE)}
    reserved(root).children.append(Node(f"variables@{pool[0]:x}", {
        "compatible": b"restricted-dma-pool\0", "reg": wide(*pool), "phandle": cells(HANDLE)}))
