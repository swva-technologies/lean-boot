#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Makes an image that starts only the programs that are named: `secure_boot.py IMAGE NEW PROGRAM...`. A
program is a file, such as the `BOOTAA64.EFI` of a distribution, or its hash in 64 digits, as the
firmware prints it when it refuses one. The new image is written, and its SHA-256 is printed."""

import hashlib
import pathlib
import re
import struct
import sys

# The page of the image that holds the list, and what it begins with.
PAGE = 4096
MARK = b"lean-boot allows"
# Before the list: the mark, the size of the list, and zeros.
HEAD = 32
# The type of a list of SHA-256 hashes: `EFI_CERT_SHA256_GUID`.
KIND = bytes.fromhex("2616c4c14c509240aca941f936934328")
# Who put a hash on the list. The firmware ignores it.
OWNER = bytes(16)
MOST = (PAGE - HEAD - 28) // 48


def hashed(file):
    """The hash of a program (decision D72): all of it but the checksum, the entry of the header for the
    signatures, and the signatures, which end the file."""
    def number(at, size=4):
        if at + size > len(file):
            raise ValueError("this is not a UEFI program")
        return int.from_bytes(file[at:at + size], "little")

    header = number(0x3c)
    if number(header + 24, 2) != 0x20b:
        raise ValueError("this is not a UEFI program of 64 bits")
    entry = rest = stop = len(file)
    if number(header + 132) > 4:
        entry, rest = header + 168, header + 176
        start, length = number(entry), number(entry + 4)
        if length:
            if start < rest or start + length != len(file):
                raise ValueError("its signatures do not end the file")
            stop = start
    return hashlib.sha256(file[:header + 88] + file[header + 92:entry] + file[rest:stop]).digest()


def listed(hashes):
    """The list in UEFI's format."""
    entries = b"".join(OWNER + one for one in hashes)
    return KIND + struct.pack("<III", 28 + len(entries), 0, 48) + entries


def filled(image, contents):
    """The image with this list in its page. Without a list, every program may start."""
    pages = [at for at in range(0, len(image), PAGE) if image.startswith(MARK, at)]
    if len(pages) != 1:
        raise ValueError(f"the image has {len(pages)} pages for a list, not one")
    if len(contents) > PAGE - HEAD:
        raise ValueError(f"the page has room for {MOST} hashes")
    page = (MARK + struct.pack("<QQ", len(contents), 0) + contents).ljust(PAGE, b"\0")
    return image[:pages[0]] + page + image[pages[0] + PAGE:]


def main():
    if len(sys.argv) < 4:
        sys.exit(__doc__)
    image, new, *programs = sys.argv[1:]
    hashes = {}
    for program in programs:
        if re.fullmatch("[0-9a-fA-F]{64}", program):
            hashes[bytes.fromhex(program)] = "a hash"
            continue
        try:
            hashes[hashed(pathlib.Path(program).read_bytes())] = program
        except (OSError, ValueError) as problem:
            sys.exit(f"{program}: {problem}")
    try:
        made = filled(pathlib.Path(image).read_bytes(), listed(hashes))
    except (OSError, ValueError) as problem:
        sys.exit(f"{image}: {problem}")
    for one, name in hashes.items():
        print(f"allowed: {one.hex()}  {name}")
    pathlib.Path(new).write_bytes(made)
    print(f"image: {hashlib.sha256(made).hexdigest()}  {new}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
