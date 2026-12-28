// SPDX-License-Identifier: MIT
//! Test program for the linked cores. It is never part of the firmware.
//!
//! It replays what each core's specification answers against the linked core, on the host
//! and as a bare-metal program on an emulated Cortex-A76. There it also counts
//! instructions, beside the same operation written directly in Rust.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod bare_metal;
mod blocks;
mod boot;
mod checks;
mod devices;
mod handles;
mod hashes;
mod mapping;
mod memory;
mod names;
mod packages;
mod partitions;
mod programs;
mod queue;
mod replay;
mod saved;
mod signatures;
mod variables;
mod volumes;
mod written;
mod written_boot;
mod written_checks;
mod written_devices;
mod written_handles;
mod written_hashes;
mod written_mapping;
mod written_memory;
mod written_names;
mod written_packages;
mod written_partitions;
mod written_programs;
mod written_queue;
mod written_saved;
mod written_signatures;
mod written_variables;
mod written_volumes;

use lean_boot_tree::{Finding, Refusal};

/// The findings a replayed tree may have.
const ROOM: usize = 24;

/// A reader to replay. It answers with how many findings it wrote.
type Read = fn(&[u8], &mut [u64], &mut [Finding]) -> Result<usize, Refusal>;

/// The readers: the linked one and the one written in Rust.
const READERS: [(&str, Read); 2] = [
    ("compiled from Lean", |tree, words, found| {
        let findings = lean_boot_tree::read(tree, words)?;
        for (to, from) in found.iter_mut().zip(findings.iter()) {
            *to = from;
        }
        Ok(findings.iter().count())
    }),
    ("written in Rust", |tree, _, found| {
        written::read(tree, found)
    }),
];

/// A memory map to replay, with where it may live.
type Live = fn(&mut memory::Space) -> Result<usize, replay::Failure>;

/// The memory maps: the linked one and the one written in Rust.
const MAPS: [(&str, Live); 2] = [
    ("compiled from Lean", memory::replay::<memory::Linked>),
    ("written in Rust", memory::replay::<written_memory::Written>),
];

/// A table of handles to replay, with where it may live.
type Keep = fn(&mut handles::Space) -> Result<usize, replay::Failure>;

/// The tables of handles: the linked one and the one written in Rust.
const TABLES: [(&str, Keep); 2] = [
    ("compiled from Lean", handles::replay::<handles::Linked>),
    (
        "written in Rust",
        handles::replay::<written_handles::Written>,
    ),
];

/// Page tables to replay, with where they may live.
type Map = fn(&mut mapping::Space) -> Result<usize, replay::Failure>;

/// The page tables: the linked ones and those written in Rust.
const MAPPERS: [(&str, Map); 2] = [
    ("compiled from Lean", mapping::replay::<mapping::Linked>),
    (
        "written in Rust",
        mapping::replay::<written_mapping::Written>,
    ),
];

/// Queues to replay.
type Serve = fn() -> Result<usize, replay::Failure>;

/// The virtio queues: the linked one and the one written in Rust.
const QUEUES: [(&str, Serve); 2] = [
    ("compiled from Lean", queue::replay::<queue::Linked>),
    ("written in Rust", queue::replay::<written_queue::Written>),
];

/// The decisions on what devices say: the linked ones and those written in Rust.
const DEVICES: [(&str, devices::Answer); 2] = [
    ("compiled from Lean", devices::linked),
    ("written in Rust", written_devices::written),
];

/// A program loader to replay.
type Open = fn() -> Result<usize, replay::Failure>;

/// The program loaders: the linked one and the one written in Rust.
const LOADERS: [(&str, Open); 2] = [
    ("compiled from Lean", programs::replay::<programs::Linked>),
    (
        "written in Rust",
        programs::replay::<written_programs::Written>,
    ),
];

/// Readers of partition tables, of FAT volumes and of directories to replay.
type Find = fn() -> Result<usize, replay::Failure>;

/// The readers of partition tables: the linked one and the one written in Rust.
const PARTITIONS: [(&str, Find); 2] = [
    (
        "compiled from Lean",
        partitions::replay::<partitions::Linked>,
    ),
    (
        "written in Rust",
        partitions::replay::<written_partitions::Written>,
    ),
];

/// The readers of FAT volumes: the linked one and the one written in Rust.
const VOLUMES: [(&str, Find); 2] = [
    (
        "compiled from Lean",
        volumes::replay::<lean_boot_fat::Volume>,
    ),
    (
        "written in Rust",
        volumes::replay::<written_volumes::Written>,
    ),
];

/// The readers of directories: the linked one and the one written in Rust.
const NAMES: [(&str, Find); 2] = [
    (
        "compiled from Lean",
        names::replay::<lean_boot_names::Names>,
    ),
    ("written in Rust", names::replay::<written_names::Written>),
];

/// The choice of what to boot, load options and dates: the linked ones and those in Rust.
const BOOT: [(&str, Find); 2] = [
    ("compiled from Lean", boot::replay::<boot::Linked>),
    ("written in Rust", boot::replay::<written_boot::Written>),
];

/// The readers of lists of packages: the linked one and the one written in Rust.
const PACKAGES: [(&str, Find); 2] = [
    ("compiled from Lean", packages::replay::<packages::Linked>),
    (
        "written in Rust",
        packages::replay::<written_packages::Written>,
    ),
];

/// The hashes: the linked one and the one written in Rust.
const HASHES: [(&str, hashes::Hash); 2] = [
    ("compiled from Lean", lean_boot_sha256::of_all),
    ("written in Rust", written_hashes::of_all),
];

/// What divides a program for its hash: the linked call and one written in Rust.
const DIVIDERS: [(&str, checks::Divide); 2] = [
    ("compiled from Lean", lean_boot_authenticode::places),
    ("written in Rust", written_checks::places),
];

/// What looks for a hash in a list.
const LISTS: [(&str, checks::Allows); 2] = [
    ("compiled from Lean", lean_boot_hash_list::allows),
    ("written in Rust", written_checks::allows),
];

/// What looks at what surrounds a signed list.
const FRAMES: [(&str, checks::Fits); 2] = [
    ("compiled from Lean", lean_boot_signed_list::fits),
    ("written in Rust", written_checks::fits),
];

/// What checks a signature: the linked call and one written in Rust.
const SIGNATURES: [(&str, signatures::Signed); 2] = [
    ("compiled from Lean", lean_boot_signature::signed),
    ("written in Rust", written_signatures::signed),
];

/// A store of variables to replay, with where it may live.
type Store = fn(&mut variables::Space) -> Result<usize, replay::Failure>;

/// The stores of variables: the linked one and the one written in Rust.
const STORES: [(&str, Store); 2] = [
    ("compiled from Lean", variables::replay::<variables::Linked>),
    (
        "written in Rust",
        variables::replay::<written_variables::Written>,
    ),
];

/// What keeps variables on a disk, with where it may live.
type Last = fn(&mut saved::Space) -> Result<usize, replay::Failure>;

/// Variables on a disk: by the linked calls and written in Rust.
const DISKS: [(&str, Last); 2] = [
    ("compiled from Lean", saved::replay::<saved::Linked>),
    ("written in Rust", saved::replay::<written_saved::Written>),
];

#[cfg(not(target_os = "none"))]
fn main() -> Result<(), String> {
    // With a file of signatures, checks only those.
    if let Some(file) = std::env::args_os().nth(1) {
        let cases = std::fs::read(file).map_err(|e| e.to_string())?;
        for (name, signed) in SIGNATURES {
            let agreed = signatures::check(signed, &cases).map_err(|e| format!("{name}: {e}"))?;
            println!("signatures, {name}: {agreed} answers agree with the file");
        }
        return Ok(());
    }
    for (name, read) in READERS {
        let calls = replay::replay(read).map_err(|e| format!("device tree, {name}: {e}"))?;
        println!("device tree, {name}: {calls} answers agree with the specification");
    }
    let mut space = memory::Space::new();
    for (name, live) in MAPS {
        let calls = live(&mut space).map_err(|e| format!("memory map, {name}: {e}"))?;
        println!("memory map, {name}: {calls} answers agree with the specification");
    }
    let mut space = blocks::Space::new();
    let calls = blocks::replay(&mut space).map_err(|e| format!("small blocks: {e}"))?;
    println!("small blocks, compiled from Lean: {calls} answers agree with the specification");
    let mut space = handles::Space::new();
    for (name, keep) in TABLES {
        let calls = keep(&mut space).map_err(|e| format!("handles, {name}: {e}"))?;
        println!("handles, {name}: {calls} answers agree with the specification");
    }
    let mut space = mapping::Space::new();
    for (name, map) in MAPPERS {
        let calls = map(&mut space).map_err(|e| format!("page tables, {name}: {e}"))?;
        println!("page tables, {name}: {calls} answers agree with the specification");
    }
    for (name, open) in LOADERS {
        let calls = open().map_err(|e| format!("programs, {name}: {e}"))?;
        println!("programs, {name}: {calls} answers agree with the specification");
    }
    for (name, serve) in QUEUES {
        let calls = serve().map_err(|e| format!("virtio queue, {name}: {e}"))?;
        println!("virtio queue, {name}: {calls} answers agree with the specification");
    }
    for (name, answer) in DEVICES {
        let calls = devices::replay(answer).map_err(|e| format!("devices, {name}: {e}"))?;
        println!("devices, {name}: {calls} answers agree with the specification");
    }
    for (what, readers) in [
        ("partition tables", PARTITIONS),
        ("FAT volumes", VOLUMES),
        ("directories", NAMES),
        ("boot order, options and dates", BOOT),
        ("lists of packages", PACKAGES),
    ] {
        for (name, read) in readers {
            let calls = read().map_err(|e| format!("{what}, {name}: {e}"))?;
            println!("{what}, {name}: {calls} answers agree with the specification");
        }
    }
    for (name, hash) in HASHES {
        let calls = hashes::replay(hash).map_err(|e| format!("SHA-256, {name}: {e}"))?;
        println!("SHA-256, {name}: {calls} answers agree with the specification");
    }
    for (name, divide) in DIVIDERS {
        let calls =
            checks::replay_files(divide).map_err(|e| format!("hashed bytes, {name}: {e}"))?;
        println!("hashed bytes, {name}: {calls} answers agree with the specification");
    }
    for (name, allows) in LISTS {
        let calls = checks::replay_lists(allows).map_err(|e| format!("hash lists, {name}: {e}"))?;
        println!("hash lists, {name}: {calls} answers agree with the specification");
    }
    for (name, fits) in FRAMES {
        let calls =
            checks::replay_signed(fits).map_err(|e| format!("signed lists, {name}: {e}"))?;
        println!("signed lists, {name}: {calls} answers agree with the specification");
    }
    for (name, signed) in SIGNATURES {
        let calls = signatures::replay(signed).map_err(|e| format!("signatures, {name}: {e}"))?;
        println!("signatures, {name}: {calls} answers agree with the specification");
    }
    let mut space = [0x5a5a_5a5a_5a5a_5a5a; _];
    for (name, keep) in STORES {
        let calls = keep(&mut space).map_err(|e| format!("variables, {name}: {e}"))?;
        println!("variables, {name}: {calls} answers agree with the specification");
    }
    let mut space = saved::Space::new();
    for (name, last) in DISKS {
        let calls = last(&mut space).map_err(|e| format!("variables on a disk, {name}: {e}"))?;
        println!("variables on a disk, {name}: {calls} answers agree with the specification");
    }
    Ok(())
}
