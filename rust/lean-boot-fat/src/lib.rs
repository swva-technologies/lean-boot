// SPDX-License-Identifier: MIT
//! Reads FAT12, FAT16 and FAT32 volumes: which sectors hold a file or a directory.
//!
//! The answers come from Lean code, `LeanBoot.Core.Fat`, that `build.rs` compiles and links.
//! It is proved to do what `LeanBoot.Spec.Fat` says. A caller that reads what it answers keeps
//! every promise of `LeanBoot.Fat.FilePromise` and `LeanBoot.Fat.DirectoryPromise`, whatever
//! the volume holds: every chain stops, every sector is inside the partition, and the bytes are
//! those that the chain names. This crate decides nothing: it gives the answers types.

#![no_std]
#![allow(unsafe_code)]

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The words of a volume.
const WORDS: usize = 32;

/// The bytes of the allocation table that are looked at together.
pub const WINDOW: usize = 8192;
/// The most bytes of a directory.
pub const DIRECTORY: u64 = 1 << 21;
/// How often a walk asks what to read, at most.
const ASKS: u32 = 1 << 25;

/// A volume whose first sector was accepted.
#[derive(Clone, Debug)]
pub struct Volume {
    words: [u64; WORDS],
}

/// Where the root directory is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Root {
    /// In these sectors: FAT12 and FAT16.
    Fixed {
        /// The first.
        sector: u64,
        /// How many there are.
        sectors: u64,
    },
    /// In the chain from this cluster: FAT32.
    Chain(u64),
}

/// A place in the chain of a file: a cluster, and how many come before it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    /// The cluster.
    pub cluster: u64,
    /// How many come before it.
    pub index: u64,
}

/// Sectors to read, and which of their bytes are meant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Run {
    /// The first sector.
    pub sector: u64,
    /// How many there are.
    pub sectors: u64,
    /// The bytes to leave out at the start.
    pub skip: u64,
    /// The bytes that come then.
    pub bytes: u64,
}

/// What to do next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Next {
    /// Read this. It is the next part.
    Run(Run),
    /// Read this part of the allocation table, and ask again with it.
    Table {
        /// Its number.
        number: u64,
        /// Its first sector.
        sector: u64,
        /// How many sectors it has.
        sectors: u64,
    },
    /// Nothing. Everything was read.
    Finished,
    /// The chain is broken.
    Refused,
}

impl Volume {
    /// Reads the first sector of a volume of so many blocks. `None` if it is no FAT volume, or
    /// one that contradicts itself, or if its sectors are not the blocks of the device.
    #[must_use]
    pub fn open(sector: &[u8], blocks: u64) -> Option<Self> {
        let mut words = [0; WORDS];
        let (n, p) = (sector.len() as u64, words.as_mut_ptr());
        // SAFETY: the core loads only from the `n` bytes and touches only the 32 words. Both
        // facts are proved in Lean. The two cannot overlap, and nothing keeps either pointer.
        unsafe { linked::lean_boot_fat_open(n, WORDS as u64, blocks, sector.as_ptr(), p) };
        let accepted = words[0] == 0;
        accepted.then_some(Self { words })
    }

    /// The bits of an entry of the allocation table: 12, 16 or 32.
    #[must_use]
    pub const fn bits(&self) -> u64 {
        self.words[1]
    }

    /// The bytes of a sector.
    #[must_use]
    pub const fn sector(&self) -> u64 {
        self.words[2]
    }

    /// The bytes of a cluster.
    #[must_use]
    pub const fn cluster(&self) -> u64 {
        self.words[3].saturating_mul(self.words[2])
    }

    /// How many clusters there are.
    #[must_use]
    pub const fn clusters(&self) -> u64 {
        self.words[9]
    }

    /// Whether another volume is laid out in the same way.
    #[must_use]
    pub fn is_like(&self, other: &Self) -> bool {
        // Up to the root directory's cluster. The rest changes with each read.
        self.words.get(1..=10) == other.words.get(1..=10)
    }

    /// Where the root directory is.
    #[must_use]
    pub const fn root(&self) -> Root {
        if self.words[7] == 0 {
            Root::Chain(self.words[10])
        } else {
            Root::Fixed {
                sector: self.words[6],
                sectors: self.words[7],
            }
        }
    }

    /// Starts to read a file: `length` bytes from `offset` on, or as many as there are. `from`
    /// is a place in its chain that was reached before, if there is one.
    pub fn file(
        &mut self,
        first: u64,
        size: u64,
        from: Option<Place>,
        offset: u64,
        length: u64,
    ) -> Walk<'_> {
        let from = from.unwrap_or(Place {
            cluster: first,
            index: 0,
        });
        let (w, p) = (WORDS as u64, self.words.as_mut_ptr());
        let (index, cluster) = (from.index, from.cluster);
        // SAFETY: as in `open`.
        unsafe { linked::lean_boot_fat_file(w, first, size, index, cluster, offset, length, p) };
        Walk::new(self)
    }

    /// Starts to read a directory, all of it.
    pub fn directory(&mut self, first: u64) -> Walk<'_> {
        // SAFETY: as in `open`.
        unsafe { linked::lean_boot_fat_directory(WORDS as u64, first, self.words.as_mut_ptr()) };
        Walk::new(self)
    }
}

/// A way along a chain.
#[derive(Debug)]
pub struct Walk<'v> {
    volume: &'v mut Volume,
    /// How often it may still ask. 0 after a refusal.
    asks: u32,
}

impl<'v> Walk<'v> {
    const fn new(volume: &'v mut Volume) -> Self {
        Self { volume, asks: ASKS }
    }

    /// What to do next. `table` is a part of the allocation table with its number, if one is at
    /// hand. After [`Next::Refused`] every answer is that.
    pub fn next(&mut self, table: Option<(u64, &[u8])>) -> Next {
        let Some(asks) = self.asks.checked_sub(1) else {
            return Next::Refused;
        };
        self.asks = asks;
        // No part has the last number.
        let (number, table) = table.unwrap_or((u64::MAX, &[]));
        let (n, w, p) = (
            table.len() as u64,
            WORDS as u64,
            self.volume.words.as_mut_ptr(),
        );
        // SAFETY: as in `Volume::open`.
        unsafe { linked::lean_boot_fat_follow(n, w, number, table.as_ptr(), p) };
        let words = &self.volume.words;
        match words[0] {
            0 => Next::Run(Run {
                sector: words[18],
                sectors: words[19],
                skip: words[20],
                bytes: words[21],
            }),
            1 => Next::Table {
                number: words[18],
                sector: words[19],
                sectors: words[20],
            },
            2 => Next::Finished,
            _ => {
                self.asks = 0;
                Next::Refused
            }
        }
    }

    /// The place that was reached. After [`Next::Finished`], a later read of the same file can
    /// go on from there.
    #[must_use]
    pub const fn place(&self) -> Place {
        Place {
            cluster: self.volume.words[12],
            index: self.volume.words[13],
        }
    }
}
