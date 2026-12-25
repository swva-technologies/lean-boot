#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Reads the built firmware: it allocates nothing, and its header is right."""

import struct
import sys

from rust_tools import firmware, llvm, run

# A name in Rust's allocation interface, in the `alloc` crate, or in C's or Lean's.
ALLOCATES = ("__rust_alloc", "__rust_dealloc", "__rust_realloc", "__rg_", "__rdl_",
             "5alloc", "malloc", "lean_alloc")

# The bytes of all page tables.
PAGE_TABLES = 128 * 4096


def problems(elf, image):
    names = run([llvm("llvm-nm"), "--format=just-symbols", elf]).split()
    for core in ["lean_boot_tree_read", "lean_boot_memory_take", "lean_boot_handles_install",
                 "lean_boot_loader_next", "lean_boot_mapping_permit", "lean_boot_queue_receive",
                 "lean_boot_disk_refusal", "lean_boot_crc32", "lean_boot_gpt_entries",
                 "lean_boot_fat_follow", "lean_boot_names_next"]:
        if not any(core in name for name in names):
            yield f"the firmware has no {core}: its symbols are missing, or a core is"
    for name in names:
        if any(part in name for part in ALLOCATES):
            yield f"the firmware allocates: {name}"
    data = image.read_bytes()
    (text_offset, size, flags, r2, r3, r4, magic, r5) = struct.unpack_from("<QQQQQQ4sI", data, 8)
    if magic != b"ARM\x64" or text_offset or flags != 0b1010 or r2 or r3 or r4 or r5:
        yield "the image header is not the one the platform contract states"
    if size % 4096 or size < len(data):
        yield f"the header states a size of {size}, and the file has {len(data)} bytes"
    # They are all zero at first, and so is what lies beside them.
    if size - len(data) < PAGE_TABLES:
        yield "the file holds the page tables, so something beside them is not zero"
    if not found_at_zero(elf):
        yield "the header is not at the start of the image"


def found_at_zero(elf):
    """Whether the symbol `head` is at 0."""
    listed = run([llvm("llvm-nm"), elf]).splitlines()
    return any(line.split()[1:] == ["T", "head"] and int(line.split()[0], 16) == 0
               for line in listed if len(line.split()) == 3)


def main():
    elf, image = firmware()
    found = list(problems(elf, image))
    for problem in found:
        print(problem, file=sys.stderr)
    size = struct.unpack_from("<Q", image.read_bytes(), 16)[0]
    print(f"image: {image.stat().st_size} bytes in the file, {size} in memory, "
          f"{len(found)} problems")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
