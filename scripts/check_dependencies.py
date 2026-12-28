#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""No code from outside but Cada's allocators and Lean-sha256, each at one commit: reads `cargo metadata`, Lake's manifest,
`lakefile.toml` and git."""

import json
import pathlib
import sys
import tomllib

from rust_tools import CADA, LAKE_PACKAGES, ROOT, RUST, run

# The only packages from outside, which are ours too (D70, D79), and the one commit of each.
PACKAGES = {
    "Cada": {"rev": "e56ed31637769287cda3d63afda36a22d6c05664", "url": "https://github.com/swva-technologies/cada"},
    "LeanSha256": {"rev": "605911acb1f43183f86d6edebf260d7a529c5f29",
                   "url": "https://github.com/swva-technologies/lean-sha256"},
}
# Which of Cada's crates may be used, and what each may use. Of the other, only the Lean library is.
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
        allowed = PACKAGES.get(package["name"])
        if allowed is None:
            yield f"Lean package {package['name']} is not in this gate's list"
        elif package.get("type") != "git" or any(package.get(key) != allowed[key] for key in allowed):
            yield f"Lean package {package['name']} is not the commit that this gate names"
    for required in tomllib.loads((ROOT / "lakefile.toml").read_text()).get("require", []):
        name = required.get("name")
        allowed = PACKAGES.get(name, {})
        if required != {"name": name, "git": allowed.get("url"), "rev": allowed.get("rev")}:
            yield f"lakefile.toml requires {name} otherwise than this gate names it"
    # Lake and Cargo build what is checked out, whatever the manifest says.
    for name, package in PACKAGES.items():
        checkout = LAKE_PACKAGES / name
        git = ["git", "-C", str(checkout)]
        if pathlib.Path(run([*git, "rev-parse", "--show-toplevel"]).strip()).resolve() != checkout.resolve():
            yield f"{name} is not a checkout of its own"
        if run([*git, "rev-parse", "HEAD"]).strip() != package["rev"]:
            yield f"{name} is checked out at another commit than the one that this gate names"
        for line in run([*git, "status", "--porcelain", "--untracked-files=all"]).splitlines():
            yield f"{name} is changed: {line.strip()}"


def main():
    found = list(problems())
    for problem in found:
        print(problem, file=sys.stderr)
    print(f"dependencies: {len(found)} problems")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
