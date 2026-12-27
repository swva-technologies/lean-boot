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
    let script = here.join("image.ld");
    for input in [&root.join("lean/LeanBoot"), &script] {
        println!("cargo::rerun-if-changed={}", input.display());
    }
    for (module, generator, vectors) in [
        ("DeviceTree.Spec", "TreeVectors.lean", "tree.vectors"),
        ("MemoryMap.Spec", "MemoryVectors.lean", "memory.vectors"),
        ("SmallBlocks.Spec", "BlockVectors.lean", "blocks.vectors"),
        ("Handles.Spec", "HandleVectors.lean", "handles.vectors"),
        ("Mapping.Spec", "MappingVectors.lean", "mapping.vectors"),
        ("Loader.Spec", "ProgramVectors.lean", "programs.vectors"),
        ("Virtqueue.Spec", "QueueVectors.lean", "queue.vectors"),
        ("Devices.Spec", "DeviceVectors.lean", "devices.vectors"),
        ("Crc32.Spec", "PartitionVectors.lean", "partitions.vectors"),
        ("Fat.Spec", "FatVectors.lean", "volumes.vectors"),
        ("Names.Spec", "NameVectors.lean", "names.vectors"),
        (
            "Variables.Spec",
            "VariableVectors.lean",
            "variables.vectors",
        ),
        ("BootOrder.Spec", "BootVectors.lean", "boot.vectors"),
        ("Sha256.Spec", "HashVectors.lean", "hashes.vectors"),
        (
            "Authenticode.Spec",
            "AuthenticodeVectors.lean",
            "files.vectors",
        ),
        ("HashList.Spec", "ListVectors.lean", "lists.vectors"),
        ("Hii.Spec", "PackageVectors.lean", "packages.vectors"),
    ] {
        let generator = here.join(generator);
        println!("cargo::rerun-if-changed={}", generator.display());
        // The rest of what a generator imports is built with it.
        lake(&root, &["build", &format!("LeanBoot.{module}")])?;
        let generator = generator.to_str().ok_or("the path is not UTF-8")?;
        let made = lake(&root, &["env", "lean", "--run", generator])?;
        fs::write(out.join(vectors), made)?;
    }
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
