// SPDX-License-Identifier: MIT
//! Reads a flattened device tree.
//!
//! The reader is Lean code, `LeanBoot.DeviceTree.Impl`, that `build.rs` compiles and
//! links. It is proved to answer what `LeanBoot.DeviceTree.Spec` says, on every input,
//! inside the memory it is given and in a bounded amount of work. This crate decides
//! nothing: it hands memory to the reader and gives its answer types.

#![no_std]
#![allow(unsafe_code)]

use core::ops::Range;

/// The linked reader, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// Words the reader keeps for itself, before those of the findings.
const OWN: usize = 32;
/// Words of one finding.
const EACH: usize = 8;

/// How many words the reader needs to answer with this many findings.
#[must_use]
pub const fn words(findings: usize) -> usize {
    OWN.saturating_add(EACH.saturating_mul(findings))
}

/// Why a tree is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// It is not in the format, or a node the firmware needs makes no sense.
    Malformed,
    /// It describes more than there is room for.
    Full,
}

/// What a finding is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A range of RAM.
    Memory,
    /// A range that is never handed out.
    Reserved,
    /// The same, and nobody may map it.
    Unmapped,
    /// A pool that devices can reach.
    Pool,
    /// The registers of the interrupt controller's distributor.
    Distributor,
    /// The registers of its CPU interface.
    CpuInterface,
    /// The virtual timer, by its interrupt.
    Timer,
    /// How PSCI is called.
    Psci,
    /// The registers of a virtio device.
    Virtio,
    /// The registers of a PL011.
    Uart,
    /// The registers of a PL031.
    Clock,
    /// A range of RAM that some devices are limited to.
    Window,
    /// The registers of a virtio device that is reserved: the operating system leaves it alone.
    Kept,
}

/// One thing the tree describes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Finding {
    /// What it is.
    pub kind: Kind,
    /// Where its node's name is in the tree, without the closing zero. Empty and at 0
    /// for an entry of the reservation block, which has no node.
    pub name: Range<u64>,
    /// Its first address, or 0 if it has none.
    pub start: u64,
    /// How many bytes it has. They do not run past the end of the address space.
    pub length: u64,
    /// Its interrupt, by the controller's own number, or 0.
    pub interrupt: u64,
    /// Whether its interrupt is edge-triggered. For PSCI, whether it is called with
    /// `smc` and not `hvc`.
    pub flag: bool,
    /// The handle of a pool, a reserved range or a window, or of the pool or window that a
    /// device must use. 0 if there is none.
    pub link: u64,
}

/// What a tree describes, in its order.
#[derive(Clone, Copy, Debug)]
pub struct Findings<'w> {
    words: &'w [[u64; EACH]],
}

impl<'w> Findings<'w> {
    /// Each finding.
    pub fn iter(&self) -> impl Iterator<Item = Finding> + Clone + use<'w> {
        self.words.iter().filter_map(|&words| decode(words))
    }

    /// Each finding of one kind.
    pub fn of(&self, kind: Kind) -> impl Iterator<Item = Finding> + Clone + use<'w> {
        self.iter().filter(move |finding| finding.kind == kind)
    }

    /// How many there are.
    #[must_use]
    pub const fn count(&self) -> usize {
        self.words.len()
    }
}

/// Gives the words of a finding their types. The reader never writes another kind.
fn decode(words: [u64; EACH]) -> Option<Finding> {
    let [
        kind,
        name,
        name_length,
        start,
        length,
        interrupt,
        flag,
        link,
    ] = words;
    let kind = match kind {
        1 => Kind::Memory,
        2 => Kind::Reserved,
        3 => Kind::Unmapped,
        4 => Kind::Pool,
        5 => Kind::Distributor,
        6 => Kind::CpuInterface,
        7 => Kind::Timer,
        8 => Kind::Psci,
        9 => Kind::Virtio,
        10 => Kind::Uart,
        11 => Kind::Clock,
        12 => Kind::Window,
        13 => Kind::Kept,
        _ => return None,
    };
    Some(Finding {
        kind,
        name: name..name.saturating_add(name_length),
        start,
        length,
        interrupt,
        flag: flag != 0,
        link,
    })
}

/// The size of the tree that starts with these bytes, or `None` if they are not a
/// tree's, or its size is not one the firmware accepts. Never more than 2 MiB.
#[must_use]
pub fn size(first: [u8; 8]) -> Option<usize> {
    // SAFETY: the call takes a number and touches no memory.
    let size = unsafe { linked::lean_boot_tree_size(u64::from_be_bytes(first)) };
    usize::try_from(size).ok().filter(|&size| size != 0)
}

/// Reads a tree. The answer is written in `words`, whatever they held.
///
/// # Errors
///
/// The tree is not in the format, or describes more than [`words`] of this length hold.
pub fn read<'w>(tree: &[u8], words: &'w mut [u64]) -> Result<Findings<'w>, Refusal> {
    let (Ok(n), Ok(w)) = (u64::try_from(tree.len()), u64::try_from(words.len())) else {
        return Err(Refusal::Malformed);
    };
    if words.len() < OWN {
        return Err(Refusal::Full);
    }
    // SAFETY: the reader loads only from the `n` bytes and touches only the `w` words, of
    // which there are 32 or more. Both facts are proved in Lean. The two slices cannot
    // overlap, and nothing keeps either pointer.
    unsafe { linked::lean_boot_tree_read(n, w, tree.as_ptr(), words.as_mut_ptr()) };
    let (own, rest) = words.split_at(OWN);
    match own {
        [0, count, ..] => {
            let (findings, _) = rest.as_chunks::<EACH>();
            let count = usize::try_from(*count).unwrap_or(usize::MAX);
            let words = findings.get(..count).ok_or(Refusal::Malformed)?;
            Ok(Findings { words })
        }
        [1, ..] => Err(Refusal::Malformed),
        _ => Err(Refusal::Full),
    }
}
