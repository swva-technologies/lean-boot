#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Reads the built firmware: it allocates nothing, its header is right, it is no larger than was
agreed, and its runtime part leaves the platform's register alone."""

import pathlib
import re
import struct
import sys
import tempfile

import secure_boot
from rust_tools import build, firmware, llvm, run

# A name in Rust's allocation interface, in the `alloc` crate, or in C's or Lean's.
ALLOCATES = ("__rust_alloc", "__rust_dealloc", "__rust_realloc", "__rg_", "__rdl_",
             "5alloc", "malloc", "lean_alloc")
# The call of Cada's region heap, which works in words that it is given.
HEAP = re.compile("^_ZN9cada_heap4Heap5alloc17h[0-9a-f]{16}E$")

# The bytes of all page tables.
PAGE_TABLES = 128 * 4096
# The most bytes that the maintainer agreed to, in the file and in memory (D61).
MOST_IN_FILE = 640 * 1024
MOST_IN_MEMORY = 1840 * 1024


def problems(elf, image):
    names = run([llvm("llvm-nm"), "--format=just-symbols", elf]).split()
    for core in ["lean_boot_tree_read", "lean_boot_memory_take", "lean_boot_handles_install",
                 "lean_boot_loader_next", "lean_boot_mapping_permit", "lean_boot_queue_receive",
                 "lean_boot_disk_refusal", "lean_boot_crc32", "lean_boot_gpt_entries",
                 "lean_boot_fat_follow", "lean_boot_names_next", "lean_boot_variables_set",
                 "lean_boot_boot_attempt", "lean_boot_option_read", "lean_boot_clock_date",
                 "lean_boot_hii_string", "lean_boot_blocks_offset", "cada_heap_alloc",
                 "lean_boot_authenticode_places", "lean_boot_sha256_update", "lean_boot_hashes_allow",
                 "lean_boot_signed_list_fits", "lean_boot_signature_verify"]:
        if not any(core in name for name in names):
            yield f"the firmware has no {core}: its symbols are missing, or a core is"
    for name in names:
        if any(part in name for part in ALLOCATES) and not HEAP.match(name):
            yield f"the firmware allocates: {name}"
    data = image.read_bytes()
    (text_offset, size, flags, r2, r3, r4, magic, r5) = struct.unpack_from("<QQQQQQ4sI", data, 8)
    if magic != b"ARM\x64" or text_offset or flags != 0b1010 or r2 or r3 or r4 or r5:
        yield "the image header is not the one the platform contract states"
    if size % 4096 or size < len(data):
        yield f"the header states a size of {size}, and the file has {len(data)} bytes"
    if len(data) > MOST_IN_FILE:
        yield f"the file has {len(data)} bytes, and {MOST_IN_FILE} are agreed"
    if size > MOST_IN_MEMORY:
        yield f"the firmware takes {size} bytes of memory, and {MOST_IN_MEMORY} are agreed"
    # They are all zero at first, and so is what lies beside them.
    if size - len(data) < PAGE_TABLES:
        yield "the file holds the page tables, so something beside them is not zero"
    if not found_at_zero(elf):
        yield "the header is not at the start of the image"


def page_problems(image):
    """What is wrong with the page for the programs that may start. `secure_boot.py` finds it by its mark,
    and the image that is released allows every program."""
    try:
        if secure_boot.filled(image.read_bytes(), b"") != image.read_bytes():
            yield "the image comes with a list of programs"
    except ValueError as problem:
        yield str(problem)


def runtime_problems(image):
    """What is wrong with the part that stays for the operating system. It is a file of
    instructions without symbols, some constants among them."""
    part = build("runtime", "-p", "lean-boot-runtime") / "lean-boot-runtime"
    if part.read_bytes() not in image.read_bytes():
        yield "the image does not hold the runtime part that was looked at"
    with tempfile.TemporaryDirectory() as directory:
        elf = pathlib.Path(directory) / "part.elf"
        run([llvm("llvm-objcopy"), "-I", "binary", "-O", "elf64-littleaarch64", "--rename-section",
             ".data=.text,code", part, elf])
        listed = run([llvm("llvm-objdump"), "-d", "--no-show-raw-insn", elf])
    if "\tret" not in listed:
        yield "the runtime part could not be read"
    for line in listed.splitlines():
        if re.search(r"\b[xw]18\b", line):
            yield f"the runtime part uses the platform's register: {line.strip()}"


def found_at_zero(elf):
    """Whether the symbol `head` is at 0."""
    listed = run([llvm("llvm-nm"), elf]).splitlines()
    return any(line.split()[1:] == ["T", "head"] and int(line.split()[0], 16) == 0
               for line in listed if len(line.split()) == 3)


def main():
    elf, image = firmware()
    found = [*problems(elf, image), *page_problems(image), *runtime_problems(image)]
    for problem in found:
        print(problem, file=sys.stderr)
    size = struct.unpack_from("<Q", image.read_bytes(), 16)[0]
    print(f"image: {image.stat().st_size} bytes in the file, {size} in memory, "
          f"{len(found)} problems")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
