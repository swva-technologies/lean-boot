# SPDX-License-Identifier: MIT
"""A virtio disk whose backend is this script, which may lie. QEMU connects to it by the vhost-user
protocol and leaves the queue and the configuration to it. So whatever a compromised backend could
do, it can do: answer wrongly, twice or never, and write to all shared memory at any time."""

import mmap
import os
import random
import select
import socket
import struct
import threading

SECTOR = 512
# Requests of the protocol, by QEMU's document `interop/vhost-user`.
GET_FEATURES, SET_FEATURES, SET_MEM_TABLE = 1, 2, 5
SET_VRING_NUM, SET_VRING_ADDR, SET_VRING_BASE, GET_VRING_BASE = 8, 9, 10, 11
SET_VRING_KICK, SET_VRING_CALL = 12, 13
GET_PROTOCOL_FEATURES, GET_QUEUE_NUM, GET_CONFIG = 15, 17, 24
# `VERSION_1`, the protocol's own features, `FLUSH`, `BLK_SIZE` and `SIZE_MAX`.
FEATURES = 1 << 32 | 1 << 30 | 1 << 9 | 1 << 6 | 1 << 1
# The configuration is asked of us.
PROTOCOL_FEATURES = 1 << 9

# What a backend can do instead of its work, each with a name for the report.
LIES = ["another request", "no such request", "too much written", "nothing written", "too little written",
        "an error", "a status that is none", "twice", "too many at once", "data that changes", "a ring that changes",
        "descriptors that change", "false data", "interrupts for nothing"]
# What it can state of itself.
SHAPES = [{}, {}, {}, {"capacity": 0}, {"capacity": (1 << 64) - 1}, {"capacity": 7}, {"block": 0},
          {"block": 3}, {"block": 1 << 31}, {"block": 4096}, {"most": 0}, {"most": 1}, {"most": 513}]


class HostileDisk:
    """A disk that holds these bytes, and lies about one request in `each`, by this seed. The first
    `honest` requests are answered well, so that the lies come at different times."""

    def __init__(self, path, contents, seed, pool):
        self.contents, self.pool = bytearray(contents), pool
        self.numbers = random.Random(seed)
        self.each = self.numbers.choice([1, 5, 30, 300])
        self.honest = self.numbers.choice([0, 5, 30, 150, 400])
        self.shape = self.numbers.choice(SHAPES)
        self.lies, self.outside, self.served = [], [], 0
        self.regions, self.queue, self.kick, self.call = [], {}, None, None
        self.scribbles = []
        # Everything QEMU handed over, to give back at the end: there are hundreds of these disks.
        self.files, self.mapped = [], []
        self.listening = socket.socket(socket.AF_UNIX)
        self.listening.bind(str(path))
        self.listening.listen(1)
        self.problem = None
        self.thread = threading.Thread(target=self.run, daemon=True)
        self.thread.start()

    def run(self):
        end, _ = self.listening.accept()
        try:
            while True:
                waiting = [end] + ([self.kick] if self.kick is not None else [])
                ready, _, _ = select.select(waiting, [], [], 0.0005 if self.scribbles else None)
                if end in ready and not self.answer(end):
                    return
                if self.kick is not None and self.kick in ready:
                    os.read(self.kick, 8)
                    self.serve()
                self.scribble()
        except ConnectionError:
            pass
        except Exception as e:  # A mistake in here must not pass for a good firmware.
            self.problem = repr(e)
        finally:
            for memory in self.mapped:
                memory.close()
            for file in self.files:
                os.close(file)
            end.close()
            self.listening.close()

    def answer(self, end):
        """Answers one message of QEMU's. `False` if there are no more."""
        head, files, _, _ = socket.recv_fds(end, 12, 8)
        self.files += files
        if not head:
            return False
        request, flags, size = struct.unpack("<3I", head)
        body = end.recv(size, socket.MSG_WAITALL) if size else b""
        reply = None
        if request == GET_FEATURES:
            reply = struct.pack("<Q", FEATURES)
        elif request == GET_PROTOCOL_FEATURES:
            reply = struct.pack("<Q", PROTOCOL_FEATURES)
        elif request == GET_QUEUE_NUM:
            reply = struct.pack("<Q", 1)
        elif request == GET_CONFIG:
            reply = body[:12] + self.configuration()[:size - 12].ljust(size - 12, b"\0")
        elif request == SET_MEM_TABLE:
            self.regions = []
            for i, file in enumerate(files):
                guest, length, user, offset = struct.unpack_from("<4Q", body, 8 + 32 * i)
                self.mapped.append(mmap.mmap(file, offset + length))
                self.regions.append((guest, length, user, self.mapped[-1], offset))
        elif request == SET_VRING_NUM:
            self.queue["size"] = struct.unpack("<II", body)[1]
        elif request == SET_VRING_ADDR:
            _, _, table, used, available, _ = struct.unpack("<IIQQQQ", body)
            self.queue.update(table=table, used=used, available=available)
        elif request == SET_VRING_BASE:
            self.queue["next"] = struct.unpack("<II", body)[1]
            self.queue["done"] = self.queue["next"]
        elif request == GET_VRING_BASE:
            reply = struct.pack("<II", 0, self.queue.get("next", 0))
            # The device is reset, and its memory is not ours any more.
            self.kick, self.scribbles = None, []
        elif request in (SET_VRING_KICK, SET_VRING_CALL) and files:
            if request == SET_VRING_KICK:
                self.kick = files[0]
            else:
                self.call = files[0]
        if reply is not None:
            end.sendall(struct.pack("<3I", request, 5, len(reply)) + reply)
        elif flags & 8:
            end.sendall(struct.pack("<3IQ", request, 5, 8, 0))
        return True

    def configuration(self):
        shape = {"capacity": len(self.contents) // SECTOR, "most": 1 << 20, "block": SECTOR, **self.shape}
        return struct.pack("<QIIHBBI", shape["capacity"], shape["most"], 126, 0, 0, 0, shape["block"]).ljust(
            60, b"\0")

    def place(self, address, length, ring=False):
        """Where some memory is: that of the guest, or for a ring that of QEMU."""
        for guest, size, user, memory, offset in self.regions:
            start = user if ring else guest
            if start <= address and address + length <= start + size:
                return memory, address - start + offset, address - start + guest
        raise ValueError(f"no memory at {address:#x} +{length:#x}")

    def load(self, address, form, ring=False):
        memory, at, _ = self.place(address, struct.calcsize(form), ring)
        return struct.unpack_from(form, memory, at)

    def store(self, address, data, ring=False):
        memory, at, _ = self.place(address, len(data), ring)
        memory[at:at + len(data)] = data

    def allowed(self, address, length):
        """Notes memory that the firmware names and that is not in the pool. Who changes what is in
        the descriptors cannot tell."""
        start, size = self.pool
        if not (start <= address and address + length <= start + size):
            if "descriptors that change" not in self.lies:
                self.outside.append((address, length))
            return False
        return True

    def serve(self):
        """Does what is asked for, or not."""
        queue = self.queue
        for part, length in [("table", 16 * queue["size"]), ("available", 4 + 2 * queue["size"]),
                             ("used", 4 + 8 * queue["size"])]:
            _, _, guest = self.place(queue[part], length, True)
            if not self.allowed(guest, length):
                return
        _, index = self.load(queue["available"], "<HH", True)
        while queue["next"] != index:
            [head] = self.load(queue["available"] + 4 + 2 * (queue["next"] % queue["size"]), "<H", True)
            queue["next"] = queue["next"] + 1 & 0xffff
            parts, at = [], head
            for _ in range(queue["size"]):
                place = queue["table"] + 16 * (at % queue["size"])
                address, length, flags, following = self.load(place, "<QIHH", True)
                parts.append((address, length, flags & 2))
                if not flags & 1:
                    break
                at = following
            if all(self.allowed(address, length) for address, length, _ in parts):
                self.do(head, parts)

    def do(self, head, parts):
        """Does one request."""
        self.served += 1
        kind, _, sector = self.load(parts[0][0], "<IIQ")
        lie = None
        if self.served > self.honest and self.numbers.randrange(self.each) == 0:
            lie = self.numbers.choice(LIES)
            self.lies.append(lie)
        written, state = 1, 0
        if kind == 1 and lie != "false data":
            # A write that is reported as done, and may not be there.
            for address, length, _ in parts[1:-1]:
                memory, at, _ = self.place(address, length)
                room = max(len(self.contents) - sector * SECTOR, 0)
                data = memory[at:at + min(length, room)]
                self.contents[sector * SECTOR:sector * SECTOR + len(data)] = data
                sector += length // SECTOR
        buffers = [(address, length) for address, length, writable in parts[1:-1] if writable]
        for address, length in buffers:
            data = bytes(self.contents[sector * SECTOR:sector * SECTOR + length]).ljust(length, b"\0")
            if lie == "false data":
                data = self.noise(data)
            self.store(address, data)
            written += length
            sector += length // SECTOR
        if lie == "an error":
            state = self.numbers.choice([1, 2])
        if lie == "a status that is none":
            state = self.numbers.randrange(3, 256)
        written = {"too much written": written + self.numbers.choice([1, 512, 0xffff_0000]) & 0xffff_ffff,
                   "nothing written": 0, "too little written": written - 1}.get(lie, written)
        self.store(parts[-1][0], bytes([state]))
        name = {"another request": self.numbers.randrange(self.queue["size"]),
                "no such request": self.numbers.randrange(64, 1 << 32)}.get(lie, head)
        self.finish(name, written)
        if lie == "twice":
            self.finish(name, written)
        if lie == "too many at once":
            self.queue["done"] = self.queue["done"] + self.numbers.randrange(2, 65536) & 0xffff
            self.store(self.queue["used"] + 2, struct.pack("<H", self.queue["done"]), True)
        size = self.queue["size"]
        if lie == "data that changes":
            self.scribbles += [(self.place(address, length)[:2], length) for address, length, _ in parts]
        if lie == "a ring that changes":
            self.scribbles.append((self.place(self.queue["used"], 4 + 8 * size, True)[:2], 4 + 8 * size))
        if lie == "descriptors that change":
            self.scribbles.append((self.place(self.queue["table"], 16 * size, True)[:2], 16 * size))
        self.interrupt()
        if lie == "interrupts for nothing":
            for _ in range(200):
                self.interrupt()
        # What changes does so right after the firmware was told, too.
        for _ in range(50 if self.scribbles else 0):
            self.scribble()

    def finish(self, name, written):
        queue = self.queue
        self.store(queue["used"] + 4 + 8 * (queue["done"] % queue["size"]), struct.pack("<II", name, written), True)
        queue["done"] = queue["done"] + 1 & 0xffff
        self.store(queue["used"] + 2, struct.pack("<H", queue["done"]), True)

    def interrupt(self):
        if self.call is not None:
            os.write(self.call, struct.pack("<Q", 1))

    def noise(self, data):
        """The same data with some bytes changed."""
        data = bytearray(data)
        for _ in range(self.numbers.randint(1, 8) if data else 0):
            data[self.numbers.randrange(len(data))] = self.numbers.randrange(256)
        return bytes(data)

    def scribble(self):
        """Changes a few numbers in memory that has already been handed over."""
        for (memory, at), length in self.scribbles[-4:]:
            place = at + (self.numbers.randrange(length) & -2)
            memory[place:place + 1] = bytes([self.numbers.randrange(256)])
