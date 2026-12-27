#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Builds the released image from nothing, in a directory of another name, and compares it with the
one that is built here and with the SHA-256 in `image.sha256`. With `--write`, that file is written."""

import hashlib
import pathlib
import shutil
import subprocess
import sys
import tempfile

from rust_tools import ROOT, firmware

STATED = ROOT / "image.sha256"
NAME = "lean-boot.img"


def digest(image):
    return hashlib.sha256(pathlib.Path(image).read_bytes()).hexdigest()


def elsewhere():
    """The digest of an image that is built from a copy of the files that git knows."""
    with tempfile.TemporaryDirectory() as directory:
        tree = pathlib.Path(directory) / "another name"
        listed = subprocess.run(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
                                cwd=ROOT, check=True, capture_output=True, text=True).stdout
        for name in listed.split("\0"):
            if name and ((ROOT / name).is_file() or (ROOT / name).is_symlink()):
                (tree / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / name, tree / name, follow_symlinks=False)
        code = "import rust_tools; print(rust_tools.firmware()[1])"
        done = subprocess.run([sys.executable, "-c", code], cwd=tree / "scripts", capture_output=True, text=True)
        if done.returncode != 0:
            sys.exit(f"the copy cannot be built:\n{done.stdout}{done.stderr}")
        return digest(done.stdout.splitlines()[-1])


def main():
    here = digest(firmware()[1])
    if sys.argv[1:] == ["--write"]:
        STATED.write_text(f"{here}  {NAME}\n")
    if STATED.read_text() != f"{here}  {NAME}\n":
        print(f"image.sha256 is not that of the image, which is {here}", file=sys.stderr)
        return 1
    there = elsewhere()
    if here != there:
        print(f"the image depends on where it is built: {here} and {there}", file=sys.stderr)
        return 1
    print(f"image: {here}, the same from two directories")
    return 0


if __name__ == "__main__":
    sys.exit(main())
