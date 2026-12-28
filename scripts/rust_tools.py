# SPDX-License-Identifier: MIT
"""What the Rust gates and tests share: where things are and how to run them."""

import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
RUST = ROOT / "rust"
# Where Lake puts the projects that this one uses, and the allocators, whose crates Cargo takes from there too.
LAKE_PACKAGES = ROOT / ".lake/packages"
CADA = LAKE_PACKAGES / "Cada"
TARGET = "aarch64-unknown-none-softfloat"
# The target of the UEFI program that tests the firmware.
PROGRAM_TARGET = "aarch64-unknown-uefi"


def fetch():
    """Has Lake get what `lake-manifest.json` names, which it does before any other work."""
    if not CADA.exists():
        done = subprocess.run(["lake", "env", "true"], cwd=ROOT, capture_output=True, text=True)
        if done.returncode != 0:
            sys.exit(f"lake failed:\n{done.stdout}{done.stderr}")


def run(command, **options):
    """What a command printed. Ends the program if the command fails."""
    fetch()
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


def build(directory, *arguments, target=TARGET):
    """Builds for a target in a directory of its own, and says where the programs are."""
    run(["cargo", "build", "--locked", "--release", "--target", target,
         "--target-dir", f"target/{directory}", *arguments])
    return RUST / "target" / directory / target / "release"


def firmware(feature=None):
    """Builds the firmware, with a feature that only tests have. Returns its ELF file and its
    image."""
    features = ["--features", feature] if feature else []
    # One directory each, since they differ in features only.
    elf = build(feature or "firmware", "-p", "lean-boot", *features) / "lean-boot"
    image = elf.with_suffix(".img")
    run([llvm("llvm-objcopy"), "-O", "binary", elf, image])
    return elf, image


def program():
    """Builds the UEFI program that tests the firmware. Returns its file."""
    return build("guest", "-p", "lean-boot-guest", target=PROGRAM_TARGET) / "lean-boot-guest.efi"
