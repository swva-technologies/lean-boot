#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Holds `unsafe` to a list of files, by what the compiler reports.

The compiler's `unsafe_code` lint is made to speak even where a file allows it. It covers
blocks, functions, implementations, inline assembly at the top level, and attributes that
name or place a symbol.
"""

import json
import os
import re
import sys

from rust_tools import PROGRAM_TARGET, RUST, TARGET, run

ALLOWED = {
    # The faces of the cores, with the declarations their build scripts write.
    "lean-boot-handles/src/lib.rs",
    "lean-boot-handles: calls.rs",
    "lean-boot-loader/src/lib.rs",
    "lean-boot-loader: calls.rs",
    "lean-boot-memory/src/lib.rs",
    "lean-boot-memory: calls.rs",
    "lean-boot-tree/src/lib.rs",
    "lean-boot-tree: calls.rs",
    # The firmware: startup, page tables, device registers.
    "lean-boot/src/start.rs",
    "lean-boot/src/pages.rs",
    "lean-boot/src/registers.rs",
    "lean-boot/src/processor.rs",
    # Its calls into programs, the pointers they give it, and its one shared state.
    "lean-boot/src/calls.rs",
    "lean-boot/src/pointers.rs",
    "lean-boot/src/state.rs",
    # The test programs, which are never part of the firmware.
    "lean-boot-test/src/bare_metal.rs",
    *(f"lean-boot-guest/src/{name}.rs" for name in (
        "child", "drivers", "events", "faults", "guest", "handles", "images", "leave", "memory",
        "tables")),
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
            # Code that a macro wrote counts where the macro is used.
            while span["expansion"]:
                span = span["expansion"]["span"]
            path = (RUST / span["file_name"]).resolve()
            built = re.search(r"/build/([a-z-]+)-[0-9a-f]+/out/(.+)$", str(path))
            if built:
                yield f"{built[1]}: {built[2]}"
            else:
                yield str(path.relative_to(RUST)) if path.is_relative_to(RUST) else str(path)


def main():
    seen = set(reported("--workspace", "--all-targets"))
    seen |= set(reported("--workspace", "--exclude", "lean-boot-guest", "--target", TARGET,
                         "--features", "lean-boot/planted-faults"))
    seen |= set(reported("-p", "lean-boot-guest", "--target", PROGRAM_TARGET))
    for name in sorted(seen - ALLOWED):
        print(f"{name}: `unsafe` is not allowed here", file=sys.stderr)
    for name in sorted(ALLOWED - seen):
        print(f"{name}: on the list, but the compiler sees no `unsafe` in it", file=sys.stderr)
    print(f"unsafe: {len(seen)} files, {len(seen ^ ALLOWED)} problems")
    return 1 if seen != ALLOWED else 0


if __name__ == "__main__":
    sys.exit(main())
