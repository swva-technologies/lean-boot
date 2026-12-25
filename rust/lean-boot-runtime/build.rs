// SPDX-License-Identifier: MIT
//! Passes the linker script to the runtime part, which is linked into a file of plain bytes.

use std::env;
use std::path::PathBuf;

fn main() -> Result<(), env::VarError> {
    let script = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?).join("part.ld");
    println!("cargo::rerun-if-changed={}", script.display());
    if env::var("CARGO_CFG_TARGET_OS")? == "none" {
        println!("cargo::rustc-link-arg-bins=-T{}", script.display());
        // With `-pie`, every address in the code or its constants would be listed among the
        // relocations, and the script refuses those.
        for argument in [
            "-pie",
            "--no-dynamic-linker",
            "-znotext",
            "--orphan-handling=error",
            "--oformat=binary",
        ] {
            println!("cargo::rustc-link-arg-bins={argument}");
        }
    }
    Ok(())
}
