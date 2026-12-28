#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Holds `unsafe` to a list of files, and each to a number of uses, by what the compiler
reports. More uses, or fewer, change the list in the same pull request, so that review sees it.

The compiler's `unsafe_code` lint is made to speak even where a file allows it. It covers
blocks, functions, implementations, inline assembly at the top level, and attributes that
name or place a symbol.
"""

import collections
import json
import os
import re
import sys

from rust_tools import CADA, PROGRAM_TARGET, RUST, TARGET, run

# Each file, and how many uses of `unsafe` the compiler sees in it.
ALLOWED = {
    # The faces of the cores, with the declarations their build scripts write.
    "lean-boot-authenticode/src/lib.rs": 1,
    "lean-boot-authenticode: calls.rs": 1,
    "lean-boot-blocks/src/lib.rs": 2,
    "lean-boot-blocks: calls.rs": 1,
    "lean-boot-clock/src/lib.rs": 2,
    "lean-boot-clock: calls.rs": 1,
    "lean-boot-crc32/src/lib.rs": 1,
    "lean-boot-crc32: calls.rs": 1,
    "lean-boot-device/src/calls.rs": 1,
    "lean-boot-device: calls.rs": 1,
    "lean-boot-fat/src/lib.rs": 4,
    "lean-boot-fat: calls.rs": 1,
    "lean-boot-handles/src/lib.rs": 6,
    "lean-boot-handles: calls.rs": 1,
    "lean-boot-hash-list/src/lib.rs": 1,
    "lean-boot-hash-list: calls.rs": 1,
    "lean-boot-loader/src/lib.rs": 2,
    "lean-boot-loader: calls.rs": 1,
    "lean-boot-mapping/src/lib.rs": 9,
    "lean-boot-mapping: calls.rs": 1,
    "lean-boot-memory/src/lib.rs": 9,
    "lean-boot-memory: calls.rs": 1,
    "lean-boot-names/src/lib.rs": 2,
    "lean-boot-names: calls.rs": 1,
    "lean-boot-option/src/lib.rs": 1,
    "lean-boot-option: calls.rs": 1,
    "lean-boot-order/src/lib.rs": 1,
    "lean-boot-order: calls.rs": 1,
    "lean-boot-packages/src/lib.rs": 1,
    "lean-boot-packages: calls.rs": 1,
    "lean-boot-partition/src/lib.rs": 4,
    "lean-boot-partition: calls.rs": 1,
    "lean-boot-queue/src/lib.rs": 3,
    "lean-boot-queue: calls.rs": 1,
    "lean-boot-saved/src/lib.rs": 6,
    "lean-boot-saved: calls.rs": 1,
    "lean-boot-sha256/src/lib.rs": 3,
    "lean-boot-sha256: calls.rs": 1,
    "lean-boot-signature/src/lib.rs": 1,
    "lean-boot-signature: calls.rs": 1,
    "lean-boot-signed-list/src/lib.rs": 1,
    "lean-boot-signed-list: calls.rs": 1,
    "lean-boot-tree/src/lib.rs": 2,
    "lean-boot-tree: calls.rs": 1,
    "lean-boot-variables/src/lib.rs": 7,
    "lean-boot-variables: calls.rs": 1,
    # Those of Cada's cores that are linked.
    "Cada: crates/cada-heap/src/lib.rs": 4,
    "cada-heap: calls.rs": 1,
    "Cada: crates/cada-tree/src/lib.rs": 13,
    "cada-tree: calls.rs": 1,
    # The firmware: startup, page tables, device registers, and memory that devices share.
    "lean-boot/src/start.rs": 16,
    "lean-boot/src/pages.rs": 6,
    "lean-boot/src/registers.rs": 12,
    "lean-boot/src/shared.rs": 3,
    "lean-boot/src/processor.rs": 9,
    # Its calls into programs, the pointers they give it, and its one shared state.
    "lean-boot/src/calls.rs": 19,
    "lean-boot/src/pointers.rs": 22,
    "lean-boot/src/state.rs": 1,
    # The part that stays for the operating system, which gives it pointers too.
    "lean-boot-runtime/src/part.rs": 24,
    "lean-boot-runtime/src/part/device.rs": 9,
    # The test programs, which are never part of the firmware.
    "lean-boot-test/src/bare_metal.rs": None,
    "lean-boot-init/src/main.rs": None,
    **{f"lean-boot-guest/src/{name}.rs": None for name in (
        "child", "devices", "drivers", "events", "faults", "files", "guest", "handles", "images", "lasting", "leave",
        "memory", "moved", "options", "packages", "paths", "secure", "tables", "variables")},
}


def reported(*arguments):
    """The files in which the compiler sees `unsafe`."""
    flags = {**os.environ, "RUSTFLAGS": "--force-warn unsafe_code"}
    said = run(["cargo", "check", "--locked", "--message-format", "json",
                "--target-dir", "target/unsafe", *arguments], env=flags)
    for line in said.splitlines():
        message = json.loads(line).get("message")
        code = message.get("code") if isinstance(message, dict) else None
        if not code or code["code"] != "unsafe_code":
            continue
        for span in message["spans"]:
            place = span["byte_start"], span["byte_end"]
            # Code that a macro wrote counts where the macro is used.
            while span["expansion"]:
                span = span["expansion"]["span"]
                place = span["byte_start"], span["byte_end"]
            path = (RUST / span["file_name"]).resolve()
            built = re.search(r"/build/([a-z0-9-]+)-[0-9a-f]+/out/(.+)$", str(path))
            if built:
                yield f"{built[1]}: {built[2]}", place
            elif path.is_relative_to(CADA):
                yield f"Cada: {path.relative_to(CADA)}", place
            else:
                inside = path.is_relative_to(RUST)
                yield str(path.relative_to(RUST)) if inside else str(path), place


def main():
    seen = set(reported("--workspace", "--all-targets"))
    seen |= set(reported("--workspace", "--exclude", "lean-boot-guest", "--target", TARGET,
                         "--features", "lean-boot/planted-faults,lean-boot/counted"))
    seen |= set(reported("-p", "lean-boot-guest", "--target", PROGRAM_TARGET))
    uses = collections.Counter(name for name, _ in seen)
    # A test program may use as much as it likes.
    free = {name for name, most in ALLOWED.items() if most is None and uses[name]}
    wrong = sorted(name for name in {*uses, *ALLOWED} - free if uses[name] != ALLOWED.get(name))
    for name in wrong:
        if name in ALLOWED:
            print(f"{name}: {uses[name]} uses of `unsafe`, and the list says {ALLOWED[name]}",
                  file=sys.stderr)
        else:
            print(f"{name}: `unsafe` is not allowed here", file=sys.stderr)
    print(f"unsafe: {len(uses)} files, {len(wrong)} problems")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
