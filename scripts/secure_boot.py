#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Says which programs may start on a guest with Secure Boot.

    secure_boot.py image [--key PUBLIC] [--lowest NUMBER] IMAGE NEW PROGRAM...
    secure_boot.py list PRIVATE NUMBER NEW PROGRAM...

The first makes an image that starts only the programs that are named, and prints its SHA-256. With a public key it also
starts those in a signed list whose number is not below the lowest one, which is 0 if none is given.

The second makes such a list, signed with the private key. Put it on the guest's first file system as
`\\EFI\\LEANBOOT\\ALLOWED.DB`, and give each list a higher number than the one before.

A program is a file, such as the `BOOTAA64.EFI` of a distribution, or its hash in 64 digits, as the firmware
prints it when it refuses one. `slh_dsa.py` makes the two keys."""

import argparse
import hashlib
import pathlib
import re
import struct
import sys

import slh_dsa

# The page of the image that holds the list, and what it begins with.
PAGE = 4096
MARK = b"lean-boot allows"
# Before the list: the mark, the size of the list, the lowest number of a signed one, and the public key.
HEAD = 64
# The type of a list of SHA-256 hashes: `EFI_CERT_SHA256_GUID`.
KIND = bytes.fromhex("2616c4c14c509240aca941f936934328")
# Who put a hash on the list. The firmware ignores it.
OWNER = bytes(16)
MOST = (PAGE - HEAD - 28) // 48
# What a signed list says that it is, and the most hashes that the firmware takes in one.
SIGNED = b"lean-boot list"
MOST_SIGNED = (16384 - slh_dsa.SIGNATURE - 2 - len(SIGNED) - 8 - 28) // 48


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


def filled(image, contents, key=bytes(32), lowest=0):
    """The image with this list in its page, and a public key for signed ones. Without a list, every program
    may start. Zeros stand for no key."""
    pages = [at for at in range(0, len(image), PAGE) if image.startswith(MARK, at)]
    if len(pages) != 1:
        raise ValueError(f"the image has {len(pages)} pages for a list, not one")
    if len(contents) > PAGE - HEAD:
        raise ValueError(f"the page has room for {MOST} hashes")
    page = (MARK + struct.pack("<QQ", len(contents), lowest) + key + contents).ljust(PAGE, b"\0")
    return image[:pages[0]] + page + image[pages[0] + PAGE:]


def message(number, hashes):
    """What is signed: the inner form of FIPS 205 for a list with its number."""
    if len(hashes) > MOST_SIGNED:
        raise ValueError(f"a signed list has room for {MOST_SIGNED} hashes")
    return slh_dsa.inner(SIGNED + struct.pack("<Q", number) + listed(hashes))


def hashes_of(programs):
    """The hashes of programs, each with where it comes from."""
    hashes = {}
    for program in programs:
        if re.fullmatch("[0-9a-fA-F]{64}", program):
            hashes[bytes.fromhex(program)] = "a hash"
            continue
        try:
            hashes[hashed(pathlib.Path(program).read_bytes())] = program
        except (OSError, ValueError) as problem:
            sys.exit(f"{program}: {problem}")
    return hashes


def number(text):
    """A number that has a place in 8 bytes."""
    value = int(text, 0)
    if not 0 <= value < 1 << 64:
        raise ValueError
    return value


def key_in(name, size):
    """The key in a file."""
    key = pathlib.Path(name).read_bytes()
    if len(key) != size or not any(key):
        raise ValueError(f"{name} is no {'public' if size == 32 else 'private'} key")
    return key


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    image = commands.add_parser("image")
    image.add_argument("--key")
    image.add_argument("--lowest", type=number)
    image.add_argument("image")
    image.add_argument("new")
    image.add_argument("programs", nargs="*")
    signed = commands.add_parser("list")
    signed.add_argument("private")
    signed.add_argument("number", type=number)
    signed.add_argument("new")
    signed.add_argument("programs", nargs="*")
    asked = parser.parse_args()
    if asked.command == "image" and asked.key is None and (asked.lowest is not None or not asked.programs):
        parser.error("without a key, name programs and no lowest number")
    hashes = hashes_of(asked.programs)
    try:
        if asked.command == "image":
            key = key_in(asked.key, 32) if asked.key else bytes(32)
            made = filled(pathlib.Path(asked.image).read_bytes(), listed(hashes), key, asked.lowest or 0)
        else:
            what = message(asked.number, list(hashes))
            made = slh_dsa.signed(key_in(asked.private, 64), what)
    except (OSError, ValueError) as problem:
        sys.exit(str(problem))
    for one, name in hashes.items():
        print(f"allowed: {one.hex()}  {name}")
    pathlib.Path(asked.new).write_bytes(made)
    print(f"{asked.command}: {hashlib.sha256(made).hexdigest()}  {asked.new}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
