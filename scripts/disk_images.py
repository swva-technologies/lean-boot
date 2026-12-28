# SPDX-License-Identifier: MIT
"""Makes the disks of the tests: FAT volumes, and partition tables around them. Nothing here is
shared with the firmware, so that a mistake in one is not made in the other too."""

import binascii
import random
import struct

# When every file was written: 24 December 2026, 17:16:34.
DATE = (2026 - 1980) << 9 | 12 << 5 | 24
TIME = 17 << 11 | 16 << 5 | 34 >> 1
LABEL = b"LEAN BOOT  "
# The GUID of a type of partitions, as every table here has it: a system partition of EFI.
SYSTEM = bytes.fromhex("28732ac11ff8d211ba4b00a0c93ec93b")


def slot(name, attributes, cluster, size):
    """An entry of a directory with a short name of 11 bytes."""
    return struct.pack("<11s3B7H I", name, attributes, 0, 0, TIME, DATE, DATE, cluster >> 16, TIME,
                       DATE, cluster & 0xffff, size)


def entry(name, number, attributes, cluster, size):
    """All slots of an entry: its long name, if it needs one, and then the short one."""
    base, _, extension = name.partition(".")
    if name == name.upper() and name.isascii() and " " not in name and len(base) <= 8 and len(
            extension) <= 3:
        return slot(f"{base:8}{extension:3}".encode(), attributes, cluster, size)
    short = f"LONG~{number:<3}{name.upper()[-3:]:3}".encode("ascii", "replace").replace(b"?", b"_")
    total = 0
    for byte in short:
        total = ((total & 1) << 7) + (total >> 1) + byte & 0xff
    units = name.encode("utf-16-le")
    count = -(len(units) // -26)
    if len(units) % 26:
        units = (units + b"\0\0").ljust(count * 26, b"\xff")
    parts = [units[26 * i:26 * i + 26] for i in range(count)]
    slots = [struct.pack("<B10s3B12sH4s", i + 1 | (i + 1 == count) << 6, part[:10], 15, 0, total,
                         part[10:22], 0, part[22:]) for i, part in enumerate(parts)]
    return b"".join(reversed(slots)) + slot(short, attributes, cluster, size)


def volume(bits, clusters, files, sector=512, each=1, seed=1, label=LABEL):
    """A FAT volume of so many clusters with these files, by their paths. What a file takes lies in
    pieces all over the volume."""
    order = random.Random(seed)
    wide = bits == 32
    root_slots = 0 if wide else 512
    reserved = 32 if wide else 1
    size = -((clusters + 2) * bits // -(8 * sector))
    data = reserved + 2 * size + root_slots * 32 // sector
    total = data + clusters * each
    image = bytearray(total * sector)
    chain = {0: 0xffffff8, 1: 0xfffffff}
    starts = list(range(3 if wide else 2, clusters - 6, 5))
    order.shuffle(starts)
    free = []

    def put(contents, first=None):
        """Puts bytes into clusters, and gives the first of them."""
        taken = [] if first is None else [first]
        while len(taken) * each * sector < len(contents):
            if not free:
                start = starts.pop()
                free.extend(range(start, start + order.randint(1, 5)))
            taken.append(free.pop(0))
        for i, cluster in enumerate(taken):
            at = (data + (cluster - 2) * each) * sector
            piece = contents[i * each * sector:(i + 1) * each * sector]
            image[at:at + len(piece)] = piece
            chain[cluster] = taken[i + 1] if i + 1 < len(taken) else 0xfffffff
        return taken[0] if taken else 0

    tree = {}
    for path, contents in files.items():
        *above, name = path.split("/")
        inner = tree
        for part in above:
            inner = inner.setdefault(part, {})
        inner[name] = contents

    def directory(inner, own, parent):
        """The bytes of a directory. Those in it get their clusters first."""
        out = slot(label, 8, 0, 0) if own is None else (
            slot(b".          ", 16, own, 0) + slot(b"..         ", 16, parent, 0))
        for number, (name, contents) in enumerate(inner.items(), 1):
            if isinstance(contents, dict):
                first = put(b"\0")
                put(directory(contents, first, own or 0), first)
                out += entry(name, number, 16, first, 0)
            else:
                out += entry(name, number, 32, put(contents), len(contents))
            # What was deleted leaves its slot behind.
            if number % 7 == 0:
                out += b"\xe5" + slot(b"DELETED TXT", 32, 5, 5)[1:]
        return out

    root = directory(tree, None, 0)
    if wide:
        put(root, 2)
    else:
        at = (reserved + 2 * size) * sector
        assert len(root) <= root_slots * 32
        image[at:at + len(root)] = root
    table = bytearray(size * sector)
    for cluster, following in chain.items():
        value = following & (1 << min(bits, 28)) - 1
        at = cluster * bits // 8
        old = int.from_bytes(table[at:at + 4].ljust(4, b"\0"), "little")
        new = old | value << (4 if bits == 12 and cluster % 2 else 0)
        table[at:at + 4] = new.to_bytes(4, "little")[:len(table[at:at + 4])]
    for i in range(2):
        at = (reserved + i * size) * sector
        image[at:at + len(table)] = table
    small = total < 65536 and not wide
    image[:36] = struct.pack("<3s8sHBHBHHBHHHII", b"\xeb\x3c\x90", b"lean", sector, each, reserved, 2,
                             root_slots, total if small else 0, 0xf8, 0 if wide else size, 32, 64, 0,
                             0 if small else total)
    rest = struct.pack("<BBBI11s8s", 0x80, 0, 0x29, 0x1234_5678, label, f"FAT{bits}   ".encode())
    if wide:
        rest = struct.pack("<IHHIHH12x", size, 0, 0, 2, 1, 6) + rest
        image[sector:sector + 512] = struct.pack("<I480xIII14xH", 0x4161_5252, 0x6141_7272, 0xffff_ffff,
                                                 0xffff_ffff, 0xaa55)
    image[36:36 + len(rest)] = rest
    image[510:512] = b"\x55\xaa"
    if wide:
        image[6 * sector:7 * sector] = image[:sector]
    return bytes(image)


def gpt(parts, block=512, entries=128, damage=()):
    """A disk with GUID partition tables, and a part or `None` for each entry. The first table is
    made wrong in the ways that `damage` names: `header` or `entries`."""
    size = entries * 128
    room = -(size // -block)
    at, placed, table = 2 + room, [], b""
    for number, part in enumerate(parts, 1):
        if part is None:
            table += bytes(128)
            continue
        blocks = -(len(part) // -block)
        placed.append((at, part))
        table += SYSTEM + bytes([number]) * 16 + struct.pack("<3Q", at, at + blocks - 1, 0) + bytes(72)
        at += blocks + 1
    table = table.ljust(size, b"\0")
    last = at + room
    disk = bytearray((last + 1) * block)

    def header(own, other, first):
        whole = struct.pack("<8s4I4Q16sQ3I", b"EFI PART", 0x1_0000, 92, 0, 0, own, other, 2 + room,
                            last - room - 1, b"lean-boot's disk", first, entries, 128,
                            binascii.crc32(table))
        return whole[:16] + struct.pack("<I", binascii.crc32(whole)) + whole[20:]

    disk[:block] = protective(last).ljust(block, b"\0")
    for own, other, first in [(1, last, 2), (last, 1, last - room)]:
        disk[own * block:own * block + 92] = header(own, other, first)
        disk[first * block:first * block + size] = table
    for first, part in placed:
        disk[first * block:first * block + len(part)] = part
    if "header" in damage:
        disk[block + 60] ^= 1
    if "entries" in damage:
        disk[2 * block + 40] ^= 1
    return bytes(disk)


def table_of(entries):
    """The first 512 bytes of a disk with these four entries, each a type, a start and a length."""
    rows = b"".join(struct.pack("<B3sB3sII", 0, b"\0\2\0", kind, b"\xff" * 3, first, count)
                    for kind, first, count in entries)
    return bytes(440) + struct.pack("<IH", 0x1bad_b007, 0) + rows.ljust(64, b"\0") + b"\x55\xaa"


def protective(last):
    """The MBR before a GUID partition table."""
    return table_of([(0xee, 1, last)])


def mbr(parts, block=512):
    """A disk with the table of an MBR, and a part or `None` for each of its four entries."""
    at, rows, disk = 8, [], bytearray(8 * block)
    for part in parts:
        blocks = -(len(part or b"") // -block)
        rows.append((0xef, at, blocks) if part else (0, 0, 0))
        disk += (part or b"").ljust(blocks * block, b"\0")
        at += blocks
    disk[:512] = table_of(rows)
    return bytes(disk)
