// SPDX-License-Identifier: MIT
//! Makes the vectors from the specification, so that they are never older than it, and
//! passes the linker script to the bare-metal form.

use std::env;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn main() -> Result<(), Box<dyn Error>> {
    let here = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?);
    let root = here.join("../..").canonicalize()?;
    let out = PathBuf::from(env::var("OUT_DIR")?);
    let generator = here.join("TreeVectors.lean");
    let script = here.join("image.ld");
    for input in [&root.join("lean/LeanBoot/Spec"), &generator, &script] {
        println!("cargo::rerun-if-changed={}", input.display());
    }
    lake(&root, &["build", "LeanBoot.Spec.DeviceTree"])?;
    let generator = generator.to_str().ok_or("the path is not UTF-8")?;
    let vectors = lake(&root, &["env", "lean", "--run", generator])?;
    fs::write(out.join("tree.vectors"), vectors)?;
    if env::var("CARGO_CFG_TARGET_OS")? == "none" {
        println!("cargo::rustc-link-arg-bins=-T{}", script.display());
    }
    Ok(())
}

/// Runs Lake at the root of the repository and returns what it printed.
fn lake(root: &Path, arguments: &[&str]) -> Result<Vec<u8>, Box<dyn Error>> {
    let done = Command::new("lake")
        .args(arguments)
        .current_dir(root)
        .output()
        .map_err(|e| format!("lake: {e} (`scripts/setup_lean.sh` installs Lean)"))?;
    if done.status.success() {
        return Ok(done.stdout);
    }
    let said = String::from_utf8_lossy(&done.stdout).into_owned();
    let error = String::from_utf8_lossy(&done.stderr);
    Err(format!("lake {arguments:?} failed:\n{said}{error}").into())
}
