// SPDX-License-Identifier: MIT
//! Passes the linker script to the firmware, which is linked to run at any address.

use std::env;
use std::path::PathBuf;

fn main() -> Result<(), env::VarError> {
    let script = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?).join("image.ld");
    println!("cargo::rerun-if-changed={}", script.display());
    if env::var("CARGO_CFG_TARGET_OS")? == "none" {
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
