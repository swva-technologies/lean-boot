// SPDX-License-Identifier: MIT
//! Test program for the linked cores. It is never part of the firmware.
//!
//! It replays what each core's specification answers against the linked core, on the host
//! and as a bare-metal program on an emulated Cortex-A76. There it also counts
//! instructions, beside the same operation written directly in Rust.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod bare_metal;
mod memory;
mod replay;
mod written;
mod written_memory;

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

#[cfg(not(target_os = "none"))]
fn main() -> Result<(), String> {
    for (name, read) in READERS {
        let calls = replay::replay(read).map_err(|e| format!("device tree, {name}: {e}"))?;
        println!("device tree, {name}: {calls} answers agree with the specification");
    }
    let mut space = memory::Space::new();
    for (name, live) in MAPS {
        let calls = live(&mut space).map_err(|e| format!("memory map, {name}: {e}"))?;
        println!("memory map, {name}: {calls} answers agree with the specification");
    }
    Ok(())
}
