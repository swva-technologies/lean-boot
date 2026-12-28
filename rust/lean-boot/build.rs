// SPDX-License-Identifier: MIT
//! Builds the runtime part, which the image holds as a file, and passes the linker script to
//! the firmware, which is linked to run at any address.

use std::env;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn main() -> Result<(), Box<dyn Error>> {
    let here = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?);
    let script = here.join("image.ld");
    println!("cargo::rerun-if-changed={}", script.display());
    if env::var("CARGO_CFG_TARGET_OS")? == "none" {
        build_part(&here.join("..").canonicalize()?)?;
        println!("cargo::rustc-link-arg-bins=-T{}", script.display());
        // `core` comes compiled for a fixed address, with constants that hold addresses.
        // `-znotext` lets the linker list those too, and startup moves them.
        for argument in [
            "-pie",
            "--no-dynamic-linker",
            "-znotext",
            "--orphan-handling=error",
        ] {
            println!("cargo::rustc-link-arg-bins={argument}");
        }
    }
    Ok(())
}

/// Links the runtime part alone, by a Cargo of its own, and puts its file where the firmware
/// includes it from. It is always built as in a release: only then can the linker see that
/// nothing in it panics.
fn build_part(workspace: &Path) -> Result<(), Box<dyn Error>> {
    const NAME: &str = "lean-boot-runtime";
    for input in [
        "Cargo.toml",
        "Cargo.lock",
        NAME,
        "lean-boot-crc32",
        "lean-boot-device",
        "lean-boot-queue",
        "lean-boot-saved",
        "lean-boot-uefi",
        "lean-boot-variables",
        "lean-boot-virtio",
        "core-build",
        "../lean/LeanBoot",
    ] {
        println!(
            "cargo::rerun-if-changed={}",
            workspace.join(input).display()
        );
    }
    let out = PathBuf::from(env::var("OUT_DIR")?);
    let target = env::var("TARGET")?;
    let mut cargo = Command::new(env::var("CARGO")?);
    // What the outer Cargo was told of flags and wrappers is not for this one.
    for name in [
        "CARGO_ENCODED_RUSTFLAGS",
        "RUSTFLAGS",
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
        "CARGO_TARGET_DIR",
        "CARGO_BUILD_TARGET",
    ] {
        cargo.env_remove(name);
    }
    let directory = out.join("part");
    let done = cargo
        .current_dir(workspace)
        .args(["build", "--release", "--locked", "--offline", "-p", NAME])
        .args(["--target", &target, "--target-dir"])
        .arg(&directory)
        .output()?;
    if !done.status.success() {
        let said = String::from_utf8_lossy(&done.stderr);
        return Err(format!("the runtime part does not build:\n{said}").into());
    }
    let built = directory.join(target).join("release").join(NAME);
    fs::copy(built, out.join("runtime.bin"))?;
    Ok(())
}
