#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Checks every file git tracks: license header, whitespace, version, no session link."""

import pathlib
import re
import subprocess
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
# Files that cannot hold a comment, or whose whole text is a license.
NO_HEADER = {"LICENSE", "lean-toolchain", "lake-manifest.json", "rust/Cargo.lock", "image.sha256"}
# The only link: Cargo finds the crates of Cada there, inside of its workspace.
LINKS = {"rust/cada": "../.lake/packages/Cada"}
SESSION_LINK = re.compile(r"claude\.ai/code/session_[A-Za-z0-9]")
# Where the version is written, beside `lakefile.toml`, which is the source.
VERSION_SITES = {
    "CLAUDE.md": r"^Lean 4\.37\.1, workspace version `([^`]+)`\.$",
    "README.md": r"^\| Version \| `([^`]+)` \|$",
    "rust/Cargo.toml": r"^version = \"([^\"]+)\"$",
}


def problems(root):
    listed = subprocess.run(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
        cwd=root, check=True, capture_output=True, text=True,
    ).stdout
    names = [n for n in listed.split("\0") if n and ((root / n).exists() or (root / n).is_symlink())]
    if not names:
        yield "git lists no files: nothing was checked"
    for name in names:
        if (root / name).is_symlink():
            if LINKS.get(name) != str((root / name).readlink()):
                yield f"{name}: a link that this gate does not know"
            continue
        try:
            text = (root / name).read_text(encoding="utf-8")
        except UnicodeDecodeError:
            yield f"{name}: not UTF-8 text"
            continue
        head = "\n".join(text.splitlines()[:3])
        if name not in NO_HEADER and "SPDX-License-Identifier: MIT" not in head:
            yield f"{name}: no `SPDX-License-Identifier: MIT` in its first three lines"
        if SESSION_LINK.search(text):
            yield f"{name}: holds a link to a private session"
        if not text.endswith("\n") or text.endswith("\n\n"):
            yield f"{name}: must end with one newline"
        for number, line in enumerate(text.split("\n"), 1):
            if line != line.rstrip() or "\t" in line:
                yield f"{name}:{number}: tab or trailing space"
    version = tomllib.loads((root / "lakefile.toml").read_text())["version"]
    for name, pattern in VERSION_SITES.items():
        found = re.findall(pattern, (root / name).read_text(), re.MULTILINE)
        if found != [version]:
            yield f"{name}: states version {found}, lakefile.toml states {version}"


def main():
    root = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT
    found = list(problems(root))
    for problem in found:
        print(problem, file=sys.stderr)
    print(f"hygiene: {len(found)} problems")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
