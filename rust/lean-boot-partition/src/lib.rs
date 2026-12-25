// SPDX-License-Identifier: MIT
//! Reads partition tables: GUID partition tables and classic MBRs.
//!
//! The answers come from Lean code, `LeanBoot.Core.Partition`, that `build.rs` compiles and
//! links. It is proved to do what `LeanBoot.Spec.Partition` says. Asked in the order of
//! `LeanBoot.Spec.Partition.table`, it keeps every promise of `LeanBoot.Partition.Promise`:
//! partitions are inside the disk and do not overlap, both checksums were checked, and the
//! backup counts only if the primary is damaged. This crate decides nothing: it gives the
//! answers types.

#![no_std]
#![allow(unsafe_code)]

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// Words the core keeps for itself, before those of the partitions.
const OWN: usize = 32;
/// Words of one partition.
const EACH: usize = 4;

/// How many entries of a table the firmware keeps room for.
pub const ENTRIES: usize = 1024;
/// The words for them.
pub const WORDS: usize = words(ENTRIES);
/// The most bytes that the entries can have.
pub const MOST_BYTES: usize = 512 * ENTRIES;

/// How many words a table of this many entries needs.
#[must_use]
pub const fn words(entries: usize) -> usize {
    OWN.saturating_add(EACH.saturating_mul(entries))
}

/// Why a table is not used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// This is no such table, or it is damaged. Another one may be used.
    Invalid,
    /// The table is intact and lists what cannot be, or more than there is room for. No other
    /// one is looked at.
    Refused,
}

/// A partition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Partition {
    /// Its number, counted from 1, by its place in the table.
    pub number: u32,
    /// Its first block.
    pub first: u64,
    /// How many blocks it has. That is never 0.
    pub blocks: u64,
    /// Its own GUID, or for an MBR the signature of the disk in the first four bytes.
    pub signature: [u8; 16],
}

/// The partitions of a table that was not refused.
#[derive(Debug)]
pub struct Table<'w> {
    words: &'w [u64],
}

impl Table<'_> {
    /// The partitions, in the order of the table.
    pub fn partitions(&self) -> impl Iterator<Item = Partition> {
        let count = self.words.get(3).copied().unwrap_or(0);
        let (rows, _) = self
            .words
            .get(OWN..)
            .unwrap_or_default()
            .as_chunks::<EACH>();
        let rows = (1..).zip(rows).take(usize::try_from(count).unwrap_or(0));
        rows.filter(|(_, row)| row[1] != 0)
            .map(|(number, &[first, blocks, low, high])| {
                let mut signature = [0; 16];
                let bytes = [low, high].into_iter().flat_map(u64::to_le_bytes);
                for (to, from) in signature.iter_mut().zip(bytes) {
                    *to = from;
                }
                Partition {
                    number,
                    first,
                    blocks,
                    signature,
                }
            })
    }
}

/// Over how many bytes this block has its checksum, if it is a GPT header. The checksum counts
/// bytes 16 to 19 as zeros.
#[must_use]
pub fn header_size(block: &[u8]) -> Option<usize> {
    let mut words = [0; OWN];
    let (n, p) = (block.len() as u64, words.as_mut_ptr());
    // SAFETY: the core loads only from the `n` bytes and touches only the words, of which
    // there are 32 or more. Both facts are proved in Lean. The two cannot overlap, and nothing
    // keeps either pointer.
    unsafe { linked::lean_boot_gpt_size(n, OWN as u64, block.as_ptr(), p) };
    let [size, ..] = words;
    usize::try_from(size).ok().filter(|size| *size != 0)
}

/// A GPT header that was accepted.
#[derive(Debug)]
pub struct Header<'w, const W: usize> {
    words: &'w mut [u64; W],
}

/// What the status word says.
fn status<const W: usize>(words: &[u64; W]) -> Result<(), Refusal> {
    match words.first() {
        Some(0) => Ok(()),
        Some(1) => Err(Refusal::Invalid),
        _ => Err(Refusal::Refused),
    }
}

impl<'w, const W: usize> Header<'w, W> {
    /// Reads the header in block `lba` of a disk with so many blocks. Its checksum is `sum`.
    ///
    /// # Errors
    ///
    /// The block is no header, or one that is not used.
    pub fn read(
        block: &[u8],
        blocks: u64,
        lba: u64,
        sum: u32,
        words: &'w mut [u64; W],
    ) -> Result<Self, Refusal> {
        const {
            assert!(OWN <= W && size_of::<usize>() == size_of::<u64>());
        }
        let (n, p) = (block.len() as u64, words.as_mut_ptr());
        let (w, sum) = (W as u64, sum.into());
        // SAFETY: as in `header_size`.
        unsafe { linked::lean_boot_gpt_header(n, w, blocks, lba, sum, block.as_ptr(), p) };
        status(words)?;
        Ok(Self { words })
    }

    /// The block where the entries start.
    #[must_use]
    pub fn first(&self) -> u64 {
        self.words.get(1).copied().unwrap_or(0)
    }

    /// How many bytes they have.
    #[must_use]
    pub fn bytes(&self) -> u64 {
        self.words.get(2).copied().unwrap_or(0)
    }

    /// Reads them. Their checksum is `sum`.
    ///
    /// # Errors
    ///
    /// They are damaged, or list what cannot be.
    pub fn entries(self, entries: &[u8], sum: u32) -> Result<Table<'w>, Refusal> {
        let (n, p) = (entries.len() as u64, self.words.as_mut_ptr());
        // SAFETY: as in `header_size`.
        unsafe { linked::lean_boot_gpt_entries(n, W as u64, sum.into(), entries.as_ptr(), p) };
        status(self.words)?;
        Ok(Table { words: self.words })
    }
}

/// Reads block 0 of a disk with so many blocks as a classic MBR.
///
/// # Errors
///
/// It is none, or one that is not used.
pub fn mbr<'w, const W: usize>(
    block: &[u8],
    blocks: u64,
    words: &'w mut [u64; W],
) -> Result<Table<'w>, Refusal> {
    const {
        assert!(OWN <= W && size_of::<usize>() == size_of::<u64>());
    }
    let (n, p) = (block.len() as u64, words.as_mut_ptr());
    // SAFETY: as in `header_size`.
    unsafe { linked::lean_boot_mbr(n, W as u64, blocks, block.as_ptr(), p) };
    status(words)?;
    Ok(Table { words })
}
