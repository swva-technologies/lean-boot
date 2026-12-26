# SPDX-License-Identifier: MIT
"""Reads and writes flattened device trees, for the tests. A node is its name, its properties, which
are bytes by name, and the nodes in it."""

import dataclasses
import struct

BEGIN, END, PROPERTY, NOTHING, OVER = 1, 2, 3, 4, 9


@dataclasses.dataclass
class Node:
    """A node of a tree."""
    name: str
    properties: dict
    children: list = dataclasses.field(default_factory=list)

    def child(self, name):
        """The node of this name in it."""
        return next(node for node in self.children if node.name == name)


def cells(*numbers):
    """Numbers of 32 bits, as a property holds them."""
    return struct.pack(f">{len(numbers)}I", *numbers)


def wide(*numbers):
    """Numbers of 64 bits, as a property holds them."""
    return struct.pack(f">{len(numbers)}Q", *numbers)


def write(root, reserved=()):
    """The bytes of a tree, whose reservation block has these ranges."""
    names, structure = b"", b""

    def token(*parts):
        nonlocal structure
        for part in parts:
            part = cells(part) if isinstance(part, int) else part
            structure += part + bytes(-len(part) % 4)

    def put(node):
        nonlocal names
        token(BEGIN, node.name.encode() + b"\0")
        for key, value in node.properties.items():
            token(PROPERTY, len(value), len(names), value)
            names += key.encode() + b"\0"
        for child in node.children:
            put(child)
        token(END)

    put(root)
    token(OVER)
    entries = b"".join(wide(*entry) for entry in (*reserved, (0, 0)))
    start = 40 + len(entries)
    total = start + len(structure) + len(names)
    header = cells(0xd00dfeed, total, start, start + len(structure), 40, 17, 16, 0, len(names), len(structure))
    return header + entries + structure + names


def read(data):
    """The root of a tree that a program we trust has written. Its reservation block has to be empty."""
    magic, _, at, strings, entries = struct.unpack_from(">5I", data)
    if magic != 0xd00dfeed or any(data[entries:entries + 16]):
        raise ValueError("not a tree without reserved ranges")

    def text(start):
        return data[start:data.index(b"\0", start)].decode()

    outer = Node("", {})
    around = [outer]
    while True:
        kind = int.from_bytes(data[at:at + 4])
        at += 4
        if kind == BEGIN:
            node = Node(text(at), {})
            around[-1].children.append(node)
            around.append(node)
            at += len(node.name.encode()) // 4 * 4 + 4
        elif kind == END:
            around.pop()
        elif kind == PROPERTY:
            size, name = struct.unpack_from(">2I", data, at)
            around[-1].properties[text(strings + name)] = data[at + 8:at + 8 + size]
            at += 8 + (size + 3) // 4 * 4
        elif kind == OVER and len(around) == 1 and len(outer.children) == 1:
            return outer.children[0]
        elif kind != NOTHING:
            raise ValueError(f"no token of a tree: {kind}")
