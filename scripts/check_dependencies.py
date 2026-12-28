#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""No code from outside but Cada's allocators, at one commit: reads `cargo metadata`, Lake's manifest,
`lakefile.toml` and git."""

import json
import pathlib
import sys
import tomllib

from rust_tools import CADA, ROOT, RUST, run

# The only package from outside, which is ours too (D70), and the one commit of it.
PACKAGE = {"name": "Cada", "rev": "e56ed31637769287cda3d63afda36a22d6c05664",
           "url": "https://github.com/swva-technologies/cada"}
# Which of its crates may be used, and what each may use.
FROM_CADA = {"cada-heap": {"cada-tree"}, "cada-tree": set()}

# Which crate may use which. The test program holds a second reader, so nothing uses it.
MAY_USE = {
    "lean-boot": {"lean-boot-blocks", "lean-boot-crc32", "lean-boot-device", "lean-boot-fat", "lean-boot-handles",
                  "lean-boot-loader", "lean-boot-mapping", "lean-boot-memory", "lean-boot-names",
                  "lean-boot-clock", "lean-boot-option", "lean-boot-order", "lean-boot-packages",
                  "lean-boot-partition", "lean-boot-runtime", "lean-boot-tree", "lean-boot-uefi",
                  "lean-boot-authenticode", "lean-boot-hash-list", "lean-boot-sha256", "lean-boot-signature",
                  "lean-boot-signed-list", "lean-boot-variables", "lean-boot-virtio"},
    "lean-boot-authenticode": set(),
    "lean-boot-blocks": {"cada-heap", "cada-tree", "lean-boot-memory"},
    "lean-boot-clock": set(),
    "lean-boot-crc32": set(),
    "lean-boot-device": set(),
    "lean-boot-fat": set(),
    "lean-boot-guest": {"lean-boot-uefi"},
    "lean-boot-handles": set(),
    "lean-boot-init": set(),
    "lean-boot-hash-list": set(),
    "lean-boot-loader": set(),
    "lean-boot-mapping": set(),
    "lean-boot-memory": set(),
    "lean-boot-names": set(),
    "lean-boot-option": set(),
    "lean-boot-order": set(),
    "lean-boot-packages": set(),
    "lean-boot-partition": set(),
    "lean-boot-queue": set(),
    "lean-boot-runtime": {"lean-boot-crc32", "lean-boot-saved", "lean-boot-uefi", "lean-boot-variables", "lean-boot-virtio"},
    # Its core calls the functions of the first.
    "lean-boot-saved": {"lean-boot-crc32", "lean-boot-variables"},
    "lean-boot-sha256": set(),
    # Its core calls the functions of the other.
    "lean-boot-signature": {"lean-boot-sha256"},
    "lean-boot-signed-list": set(),
    "lean-boot-test": {"lean-boot-authenticode", "lean-boot-blocks", "lean-boot-clock",
                       "lean-boot-hash-list", "lean-boot-option", "lean-boot-order",
                       "lean-boot-saved", "lean-boot-variables",
                       "lean-boot-crc32", "lean-boot-device", "lean-boot-fat", "lean-boot-handles",
                       "lean-boot-loader", "lean-boot-mapping", "lean-boot-memory",
                       "lean-boot-names", "lean-boot-packages", "lean-boot-partition", "lean-boot-queue",
                       "lean-boot-sha256", "lean-boot-signature", "lean-boot-signed-list", "lean-boot-tree"},
    "lean-boot-tree": set(),
    "lean-boot-uefi": set(),
    "lean-boot-variables": set(),
    "lean-boot-virtio": {"lean-boot-device", "lean-boot-queue"},
}


def problems():
    # `--locked` fails if `Cargo.lock` is not what the manifests ask for.
    data = json.loads(run(["cargo", "metadata", "--locked", "--format-version", "1"]))
    for package in data["packages"]:
        name = package["name"]
        path = pathlib.Path(package["manifest_path"]).resolve()
        listed = FROM_CADA if path == CADA.resolve() / "crates" / name / "Cargo.toml" else MAY_USE
        if package["source"] is not None or listed is MAY_USE and not path.is_relative_to(RUST):
            yield f"crate {name} comes from outside this repository"
        elif name not in listed:
            yield f"crate {name} is not in this gate's list"
        else:
            for used in {d["name"] for d in package["dependencies"]} - listed[name]:
                yield f"crate {name} may not use {used}"
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for package in manifest["packages"]:
        if package.get("type") != "git" or any(package.get(key) != PACKAGE[key] for key in PACKAGE):
            yield f"Lean package {package['name']} is not Cada at the commit that this gate names"
    for required in tomllib.loads((ROOT / "lakefile.toml").read_text()).get("require", []):
        if required != {"name": PACKAGE["name"], "git": PACKAGE["url"], "rev": PACKAGE["rev"]}:
            yield f"lakefile.toml requires {required.get('name')} otherwise than this gate names it"
    # Lake and Cargo build what is checked out, whatever the manifest says.
    git = ["git", "-C", str(CADA)]
    if pathlib.Path(run([*git, "rev-parse", "--show-toplevel"]).strip()).resolve() != CADA.resolve():
        yield "Cada is not a checkout of its own"
    if run([*git, "rev-parse", "HEAD"]).strip() != PACKAGE["rev"]:
        yield "Cada is checked out at another commit than the one that this gate names"
    for line in run([*git, "status", "--porcelain", "--untracked-files=all"]).splitlines():
        yield f"Cada is changed: {line.strip()}"


def main():
    found = list(problems())
    for problem in found:
        print(problem, file=sys.stderr)
    print(f"dependencies: {len(found)} problems")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
