#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Makes a key for signing, and signs files with it: SLH-DSA-SHA2-128s of FIPS 205, for the owner of a guest.

    slh_dsa.py key PRIVATE PUBLIC     makes a key: 64 bytes that stay secret, and 32 for everybody
    slh_dsa.py sign PRIVATE FILE NEW  writes the file with its signature in front, as the firmware reads it

Both halves of the key are files of bare bytes. A signature takes 7,856 bytes, and some seconds to make."""

import hashlib
import hmac
import os
import pathlib
import secrets
import sys
import functools

# The parameters (table 2 of the standard): bytes of a hash, layers of trees, the height of each, and the
# number and height of the trees that sign the message itself.
N, LAYERS, HEIGHT, TREES, FOREST_HEIGHT = 16, 7, 9, 14, 12
# A hash is signed as 32 digits of 4 bits, and three more for their sum.
DIGITS = 35
SIGNATURE = N * (1 + TREES * (FOREST_HEIGHT + 1) + LAYERS * (DIGITS + HEIGHT))
# What addresses are for (section 4.2).
CHAIN, CHAINS, NODE, LEAF, ROOTS, CHAIN_SECRET, LEAF_SECRET = range(7)


@functools.lru_cache(4)
def begun(seed):
    """SHA-256 after its first block, which is the same for all hashes with a key."""
    return hashlib.sha256(seed + bytes(48))


def short(seed, address, data):
    """The functions `F`, `H`, `T` and `PRF` (section 11.2.1). An address is its layer, tree, type, and three
    more numbers."""
    layer, tree, kind, *rest = address
    hash_ = begun(seed).copy()
    hash_.update(bytes([layer]) + tree.to_bytes(8, "big") + bytes([kind])
                 + b"".join(one.to_bytes(4, "big") for one in rest) + data)
    return hash_.digest()[:N]


def digits(node):
    """The digits that a hash is signed as (algorithm 7, lines 1 to 7)."""
    those = [digit for byte in node for digit in (byte >> 4, byte & 15)]
    left = sum(15 - digit for digit in those)
    return [*those, left >> 8, left >> 4 & 15, left & 15]


def chain(seed, place, number, value, first, last):
    """Goes along a chain (algorithm 5)."""
    layer, tree, leaf = place
    for step in range(first, last):
        value = short(seed, (layer, tree, CHAIN, leaf, number, step), value)
    return value


def tree_of(seed, layer, tree, kind, pair, first, leaves):
    """The rows of a tree, from the leaves to the root (algorithms 9 and 15)."""
    rows, height = [leaves], 0
    while len(rows[-1]) > 1:
        row, height, first = rows[-1], height + 1, first // 2
        rows.append([short(seed, (layer, tree, kind, pair, height, first + i), row[2 * i] + row[2 * i + 1])
                     for i in range(len(row) // 2)])
    return rows


def path(rows, index):
    """The neighbours on the way to the root."""
    return b"".join(row[index >> height ^ 1] for height, row in enumerate(rows[:-1]))


def secret(key, layer, tree, leaf, number):
    """Where a chain begins."""
    return short(key[32:48], (layer, tree, CHAIN_SECRET, leaf, number, 0), key[:16])


def layer_tree(key, layer, tree):
    """One tree of the tree of trees. Its leaves are keys for one signature each (algorithm 6)."""
    seed = key[32:48]
    leaves = []
    for leaf in range(1 << HEIGHT):
        ends = b"".join(chain(seed, (layer, tree, leaf), i, secret(key, layer, tree, leaf, i), 0, 15)
                        for i in range(DIGITS))
        leaves.append(short(seed, (layer, tree, CHAINS, leaf, 0, 0), ends))
    return tree_of(seed, layer, tree, NODE, 0, 0, leaves)


def places(start, public, message):
    """What of the forest a message chooses, and the tree and the leaf that sign the forest (algorithm 19, lines
    7 to 13)."""
    inner = hashlib.sha256(start + public + message).digest()
    chosen = hashlib.sha256(start + public[:16] + inner + bytes(4)).digest()
    forest = int.from_bytes(chosen[:21], "big")
    return ([forest >> FOREST_HEIGHT * (TREES - 1 - i) & (1 << FOREST_HEIGHT) - 1 for i in range(TREES)],
            int.from_bytes(chosen[21:28], "big") % (1 << HEIGHT * (LAYERS - 1)),
            int.from_bytes(chosen[28:30], "big") % (1 << HEIGHT))


def key_from(random):
    """The private key from 48 random bytes (algorithm 18). Its second half is the public key."""
    key = random + bytes(16)
    return random + layer_tree(key, LAYERS - 1, 0)[-1][0]


def sign(key, message, random=None):
    """The signature of a message in the standard's inner form (algorithm 19). Without random bytes it is the
    one that is always the same."""
    seed, public = key[32:48], key[32:]
    start = hmac.digest(key[16:32], (random or seed) + message, "sha256")[:N]
    chosen, tree, leaf = places(start, public, message)
    signature, roots = start, b""
    for i, index in enumerate(chosen):
        first = i << FOREST_HEIGHT
        secrets_ = [short(seed, (0, tree, LEAF_SECRET, leaf, 0, first + j), key[:16]) for j in range(1 << FOREST_HEIGHT)]
        leaves = [short(seed, (0, tree, LEAF, leaf, 0, first + j), one) for j, one in enumerate(secrets_)]
        rows = tree_of(seed, 0, tree, LEAF, leaf, first, leaves)
        signature += secrets_[index] + path(rows, index)
        roots += rows[-1][0]
    node = short(seed, (0, tree, ROOTS, leaf, 0, 0), roots)
    for layer in range(LAYERS):
        rows = layer_tree(key, layer, tree)
        signature += b"".join(chain(seed, (layer, tree, leaf), i, secret(key, layer, tree, leaf, i), 0, digit)
                              for i, digit in enumerate(digits(node))) + path(rows, leaf)
        node, leaf, tree = rows[-1][0], tree % (1 << HEIGHT), tree >> HEIGHT
    return signature


def climb(seed, address, node, index, neighbours):
    """The root of a tree from a leaf and its path."""
    for height in range(len(neighbours) // N):
        other = neighbours[N * height:N * (height + 1)]
        both = other + node if index & 1 else node + other
        index >>= 1
        node = short(seed, (*address, height + 1, index), both)
    return node


def good(public, signature, message):
    """Whether a signature is right (algorithm 20)."""
    if len(signature) != SIGNATURE:
        return False
    seed, parts = public[:16], [signature[i:i + N] for i in range(0, SIGNATURE, N)]
    chosen, tree, leaf = places(parts[0], public, message)
    at, roots = 1, b""
    for i, index in enumerate(chosen):
        index += i << FOREST_HEIGHT
        node = short(seed, (0, tree, LEAF, leaf, 0, index), parts[at])
        neighbours = b"".join(parts[at + 1:at + 1 + FOREST_HEIGHT])
        roots += climb(seed, (0, tree, LEAF, leaf), node, index, neighbours)
        at += 1 + FOREST_HEIGHT
    node = short(seed, (0, tree, ROOTS, leaf, 0, 0), roots)
    for layer in range(LAYERS):
        ends = b"".join(chain(seed, (layer, tree, leaf), i, parts[at + i], digit, 15)
                        for i, digit in enumerate(digits(node)))
        node = short(seed, (layer, tree, CHAINS, leaf, 0, 0), ends)
        neighbours = b"".join(parts[at + DIGITS:at + DIGITS + HEIGHT])
        node = climb(seed, (layer, tree, NODE, 0), node, leaf, neighbours)
        at, leaf, tree = at + DIGITS + HEIGHT, tree % (1 << HEIGHT), tree >> HEIGHT
    return node == public[16:]


def inner(message, context=b""):
    """The inner form of a message that is signed as it is, not by its hash (algorithm 22, line 8)."""
    return bytes([0, len(context)]) + context + message


def signed(key, message):
    """A message with its signature in front, which was checked."""
    signature = sign(key, message, secrets.token_bytes(16))
    if not good(key[32:], signature, message):
        raise ValueError("this private key is damaged")
    return signature + message


def main():
    match sys.argv[1:]:
        case ["key", private, public]:
            key = key_from(secrets.token_bytes(48))
            # Never over another key, and for nobody else to read.
            with open(os.open(private, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600), "wb") as file:
                file.write(key)
            pathlib.Path(public).write_bytes(key[32:])
        case ["sign", private, name, new]:
            key = pathlib.Path(private).read_bytes()
            if len(key) != 64:
                sys.exit(f"{private}: this is no private key")
            try:
                pathlib.Path(new).write_bytes(signed(key, inner(pathlib.Path(name).read_bytes())))
            except ValueError as problem:
                sys.exit(f"{private}: {problem}")
        case _:
            sys.exit(__doc__)
    return 0


if __name__ == "__main__":
    sys.exit(main())
