#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""No code from outside: reads `cargo metadata`, Lake's manifest and `lakefile.toml`."""

import json
import pathlib
import sys
import tomllib

from rust_tools import ROOT, RUST, run

# Which crate may use which. The test program holds a second reader, so nothing uses it.
MAY_USE = {
    "lean-boot": {"lean-boot-crc32", "lean-boot-device", "lean-boot-fat", "lean-boot-handles",
                  "lean-boot-loader", "lean-boot-mapping", "lean-boot-memory", "lean-boot-names",
                  "lean-boot-clock", "lean-boot-option", "lean-boot-order", "lean-boot-packages",
                  "lean-boot-partition", "lean-boot-queue", "lean-boot-runtime", "lean-boot-tree", "lean-boot-uefi"},
    "lean-boot-clock": set(),
    "lean-boot-crc32": set(),
    "lean-boot-device": set(),
    "lean-boot-fat": set(),
    "lean-boot-guest": {"lean-boot-uefi"},
    "lean-boot-handles": set(),
    "lean-boot-init": set(),
    "lean-boot-loader": set(),
    "lean-boot-mapping": set(),
    "lean-boot-memory": set(),
    "lean-boot-names": set(),
    "lean-boot-option": set(),
    "lean-boot-order": set(),
    "lean-boot-packages": set(),
    "lean-boot-partition": set(),
    "lean-boot-queue": set(),
    "lean-boot-runtime": {"lean-boot-crc32", "lean-boot-uefi", "lean-boot-variables"},
    "lean-boot-test": {"lean-boot-clock", "lean-boot-option", "lean-boot-order",
                       "lean-boot-variables",
                       "lean-boot-crc32", "lean-boot-device", "lean-boot-fat", "lean-boot-handles",
                       "lean-boot-loader", "lean-boot-mapping", "lean-boot-memory",
                       "lean-boot-names", "lean-boot-packages", "lean-boot-partition", "lean-boot-queue",
                       "lean-boot-tree"},
    "lean-boot-tree": set(),
    "lean-boot-uefi": set(),
    "lean-boot-variables": set(),
}


def problems():
    # `--locked` fails if `Cargo.lock` is not what the manifests ask for.
    data = json.loads(run(["cargo", "metadata", "--locked", "--format-version", "1"]))
    for package in data["packages"]:
        name = package["name"]
        inside = pathlib.Path(package["manifest_path"]).is_relative_to(RUST)
        if package["source"] is not None or not inside:
            yield f"crate {name} comes from outside this repository"
        elif name not in MAY_USE:
            yield f"crate {name} is not in this gate's list"
        else:
            for used in {d["name"] for d in package["dependencies"]} - MAY_USE[name]:
                yield f"crate {name} may not use {used}"
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for package in manifest["packages"]:
        yield f"Lean package {package['name']} comes from outside this repository"
    for required in tomllib.loads((ROOT / "lakefile.toml").read_text()).get("require", []):
        yield f"lakefile.toml requires {required.get('name')}"


def main():
    found = list(problems())
    for problem in found:
        print(problem, file=sys.stderr)
    print(f"dependencies: {len(found)} problems")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
