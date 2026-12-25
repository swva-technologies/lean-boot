// SPDX-License-Identifier: MIT
//! Reads the entries of FAT directories, with their long and short names.
//!
//! The answers come from Lean code, `LeanBoot.Core.Names`, that `build.rs` compiles and links.
//! It is proved to do what `LeanBoot.Spec.Names` says. This crate decides nothing: it gives the
//! answers types.

#![no_std]
#![allow(unsafe_code)]

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The words that the core works in.
const WORDS: usize = 640;
/// Where the long name is, the short one, and the one to compare with.
const LONG: usize = 32;
const SHORT: usize = 288;
const WANTED: usize = 320;

/// The most characters of a name.
pub const LONGEST: usize = 255;

/// The bits of [`Names::attributes`] that say what an entry is.
pub const DIRECTORY: u64 = 0x10;

/// The room for an entry, and the last one that was found.
#[derive(Clone, Debug)]
pub struct Names {
    words: [u64; WORDS],
}

/// Which entries to look for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wanted {
    /// Files and directories.
    Files,
    /// The name of the volume.
    Label,
}

impl Names {
    /// Room for an entry.
    #[must_use]
    pub const fn new() -> Self {
        Self { words: [0; WORDS] }
    }

    /// Finds the next entry from a slot on. `wide` is whether the volume is FAT32. `false` if
    /// there is none.
    pub fn next(&mut self, directory: &[u8], wide: bool, wanted: Wanted, slot: u64) -> bool {
        let (n, w, p) = (
            directory.len() as u64,
            WORDS as u64,
            self.words.as_mut_ptr(),
        );
        let (wide, label) = (wide.into(), (wanted == Wanted::Label).into());
        // SAFETY: the core loads only from the `n` bytes and touches only the words, of which
        // it needs 640. Both facts are proved in Lean. The two cannot overlap, and nothing
        // keeps either pointer.
        unsafe { linked::lean_boot_names_next(n, w, wide, label, slot, directory.as_ptr(), p) };
        let found = self.words[0] == 0;
        if !found {
            // Nothing is left of an entry that was found before.
            self.words.fill(0);
        }
        found
    }

    /// The slot of the entry.
    #[must_use]
    pub const fn slot(&self) -> u64 {
        self.words[1]
    }

    /// What it is, as bits.
    #[must_use]
    pub const fn attributes(&self) -> u64 {
        self.words[2]
    }

    /// Its first cluster.
    #[must_use]
    pub const fn first(&self) -> u64 {
        self.words[3]
    }

    /// Its size.
    #[must_use]
    pub const fn size(&self) -> u64 {
        self.words[4]
    }

    /// When it was made, last written and last read: each the date times 65,536, and the time.
    #[must_use]
    pub const fn times(&self) -> [u64; 3] {
        [self.words[5], self.words[6], self.words[7] << 16]
    }

    /// The characters from a word on.
    fn text(&self, start: usize, count: u64) -> impl Iterator<Item = u16> {
        let words = self.words.get(start..).unwrap_or_default().iter();
        let count = usize::try_from(count).unwrap_or(0).min(LONGEST);
        words
            .take(count)
            .map(|&word| u16::try_from(word).unwrap_or(0))
    }

    /// Its long name in UTF-16. It has none if this is empty.
    pub fn long(&self) -> impl Iterator<Item = u16> {
        self.text(LONG, self.words[8])
    }

    /// Its short name.
    pub fn short(&self) -> impl Iterator<Item = u16> {
        self.text(SHORT, self.words[9])
    }

    /// Its long name, or its short one if it has no other.
    pub fn name(&self) -> impl Iterator<Item = u16> {
        if self.words[8] == 0 {
            self.text(SHORT, self.words[9])
        } else {
            self.text(LONG, self.words[8])
        }
    }

    /// Whether one of its names is this. Capitals and small letters count as the same.
    pub fn is(&mut self, name: &[u16]) -> bool {
        let place = self.words.get_mut(WANTED..).unwrap_or_default();
        for (to, from) in place.iter_mut().zip(name) {
            *to = (*from).into();
        }
        let p = self.words.as_mut_ptr();
        // SAFETY: as in `next`.
        unsafe { linked::lean_boot_names_same(WORDS as u64, name.len() as u64, p) };
        self.words[10] == 1
    }
}

impl Default for Names {
    fn default() -> Self {
        Self::new()
    }
}
