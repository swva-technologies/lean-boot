# SPDX-License-Identifier: MIT
"""The disk that keeps variables over a restart, for the tests: what QEMU has written to it, what a
power cut would have left, and disks that somebody else has made."""

import struct
import zlib

SIZE = 1 << 20
SECTOR = 512
MARK = b"lean-boot values" + struct.pack("<Q", 1)
# Where the two copies are.
PLACES = [0x1_0000, 0x9_0000]


# Where a test's tree has the pool of this disk.
POOL = (0x4680_0000, 0x2_0000)
# The options of QEMU for this disk, which has to be the first device. `KEPT` and `LOG` stand for the files of the disk
# and of what is written to it.
FILE = "file.driver=raw,file.file.driver=file,file.file.filename=KEPT"
DEVICE = ["-device", "virtio-blk-device,drive=kept"]
LOGGED = ["-blockdev", f"driver=blklogwrites,node-name=kept,log-sector-size=512,{FILE},log.driver=file,"
          "log.filename=LOG", *DEVICE]
# The same, and it is the first disk that programs see as well.
SHOWN = [*LOGGED[:-1], f"{LOGGED[-1]},share-rw=on", *LOGGED[2:-1], f"{LOGGED[-1]},share-rw=on"]
READ_ONLY = ["-blockdev", "driver=raw,node-name=kept,read-only=on,file.driver=file,file.filename=KEPT", *DEVICE]
NO_FLUSH = ["-blockdev", "driver=raw,node-name=kept,file.driver=file,file.filename=KEPT", "-device",
            "virtio-blk-device,drive=kept,write-cache=off,config-wce=off"]
# This one answers after 13 seconds, which is not in time.
SLOW = ["-blockdev", "null-co,node-name=kept,size=1048576,latency-ns=13000000000", *DEVICE]
# This one does one write, and the next only when the device is reset.
STUCK = ["-object", "throttle-group,id=group,x-bps-write=1",
         "-blockdev", f"driver=throttle,node-name=kept,throttle-group=group,{FILE}", *DEVICE]
# This one reads and does not write.
FAILS = ["-blockdev", "driver=blkdebug,node-name=kept,image.driver=raw,image.file.driver=file,"
         "image.file.filename=KEPT,inject-error.0.event=none,inject-error.0.iotype=write", *DEVICE]


def written(log):
    """What QEMU's log says, which is in the format of Linux's `dm-log-writes`: a pair of a place and bytes for
    each write, and `None` for each flush."""
    magic, _, count, size = struct.unpack_from("<QQQI", log)
    if magic != 0x6a736677736872:
        raise ValueError("this is no log of writes")
    steps, at = [], size
    for _ in range(count):
        sector, sectors, flags, _ = struct.unpack_from("<4Q", log, at)
        at += size
        if sectors:
            steps.append((sector * size, log[at:at + sectors * size]))
            at += sectors * size
        if flags & 1:
            steps.append(None)
    return steps


def put(disk, at, data):
    """The disk after a write."""
    return disk[:at] + data + disk[at + len(data):]


def cuts(disk, steps):
    """What a cut may leave of a disk with these writes: for each write the disk before it and after it, and a list
    of disks with some of its sectors. Every write must be flushed before the next one."""
    if steps[1::2] != [None] * (len(steps) // 2) or None in steps[::2]:
        raise ValueError("a write is not followed by a flush")
    for at, data in steps[::2]:
        sectors = [(at + i, data[i:i + SECTOR]) for i in range(0, len(data), SECTOR)]
        first, others = put(disk, *sectors[0]), disk
        for sector in sectors[1:]:
            others = put(others, *sector)
        after = put(disk, at, data)
        yield disk, after, [first, others]
        disk = after


def copied(number, variables):
    """A copy of variables, each of which is the 16 bytes of its vendor, a name, attributes and data."""
    words = b""
    for vendor, name, attributes, data in variables:
        name = name.encode("utf-16le")
        words += vendor + struct.pack("<3Q", len(name), len(data), attributes)
        words += name + bytes(-len(name) % 8) + data + bytes(-len(data) % 8)
    copy = struct.pack("<2Q", number, len(words) // 8) + words
    return struct.pack("<Q", zlib.crc32(copy)) + copy


def saved(*copies):
    """A disk with the mark and one or two copies."""
    disk = put(bytes(SIZE), 0, MARK)
    for place, copy in zip(PLACES, copies):
        disk = put(disk, place, copy)
    return disk
