# SPDX-License-Identifier: MIT
"""What the Rust gates and tests share: where things are and how to run them."""

import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
RUST = ROOT / "rust"
TARGET = "aarch64-unknown-none-softfloat"


def run(command, **options):
    """What a command printed. Ends the program if the command fails."""
    done = subprocess.run(command, cwd=RUST, capture_output=True, text=True, **options)
    if done.returncode != 0:
        sys.exit(f"{command[0]} failed:\n{done.stdout}{done.stderr}")
    return done.stdout


def llvm(tool):
    """The path of a tool in the pinned Rust toolchain's `llvm-tools`."""
    sysroot = pathlib.Path(run(["rustc", "--print", "sysroot"]).strip())
    host = next(line.split()[1] for line in run(["rustc", "-vV"]).splitlines()
                if line.startswith("host:"))
    return sysroot / "lib/rustlib" / host / "bin" / tool


def build(directory, *arguments):
    """Builds for the target in a directory of its own, and says where the programs are."""
    run(["cargo", "build", "--locked", "--release", "--target", TARGET,
         "--target-dir", f"target/{directory}", *arguments])
    return RUST / "target" / directory / TARGET / "release"


def firmware(planted=False):
    """Builds the firmware. Returns its ELF file and its image."""
    features = ["--features", "planted-faults"] if planted else []
    # One directory each, since the two differ in features only.
    elf = build("planted" if planted else "firmware", "-p", "lean-boot", *features) / "lean-boot"
    image = elf.with_suffix(".img")
    run([llvm("llvm-objcopy"), "-O", "binary", elf, image])
    return elf, image
