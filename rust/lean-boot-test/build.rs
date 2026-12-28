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
        ("SavedVariables.Spec", "SavedVectors.lean", "saved.vectors"),
        ("BootOrder.Spec", "BootVectors.lean", "boot.vectors"),
        ("Sha256.Spec", "HashVectors.lean", "hashes.vectors"),
        (
            "Authenticode.Spec",
            "AuthenticodeVectors.lean",
            "files.vectors",
        ),
        ("HashList.Spec", "ListVectors.lean", "lists.vectors"),
        (
            "SignedList.Spec",
            "SignedListVectors.lean",
            "signed_lists.vectors",
        ),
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
    signature(&here, &root, &out)?;
    if env::var("CARGO_CFG_TARGET_OS")? == "none" {
        println!("cargo::rustc-link-arg-bins=-T{}", script.display());
    }
    Ok(())
}

/// Makes a signature with the script that signs, and the vectors about it.
fn signature(here: &Path, root: &Path, out: &Path) -> Result<(), Box<dyn Error>> {
    let (maker, generator) = (
        here.join("signed_file.py"),
        here.join("SignatureVectors.lean"),
    );
    for input in [&maker, &generator, &root.join("scripts/slh_dsa.py")] {
        println!("cargo::rerun-if-changed={}", input.display());
    }
    let signed = out.join("signed.bin");
    // `-B`: it leaves nothing beside the script.
    let made = Command::new("python3")
        .arg("-B")
        .arg(&maker)
        .arg(&signed)
        .status()?;
    if !made.success() {
        return Err("signed_file.py failed".into());
    }
    lake(root, &["build", "LeanBoot.SlhDsa.Spec"])?;
    let paths = generator.to_str().zip(signed.to_str());
    let (generator, signed) = paths.ok_or("the path is not UTF-8")?;
    let made = lake(root, &["env", "lean", "--run", generator, signed])?;
    fs::write(out.join("signatures.vectors"), made)?;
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
