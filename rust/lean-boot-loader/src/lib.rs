// SPDX-License-Identifier: MIT
//! Reads a program in the PE32+ format: what to copy where, and which words to relocate.
//!
//! The answers come from Lean code, `LeanBoot.Core.Loader`, that `build.rs` compiles and
//! links. It is proved to do what `LeanBoot.Spec.Loader` says, and so to keep every promise
//! of `LeanBoot.Loader.Promise`: each copy stays inside the file and inside the program, no
//! two write the same byte, and no page is both written and executed. This crate decides
//! nothing: it gives the answers types.
//!
//! [`Program`] borrows the file, because the proof is about bytes that do not change.

#![no_std]
#![allow(unsafe_code)]

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// Words the core keeps for itself, before those of the parts.
const OWN: usize = 32;
/// Words of one part.
const EACH: usize = 4;

/// How many parts the firmware keeps room for: the headers and 96 sections.
pub const PARTS: usize = 97;

/// How many words a program of this many parts needs.
#[must_use]
pub const fn words(parts: usize) -> usize {
    OWN.saturating_add(EACH.saturating_mul(parts))
}

/// Why a file is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// It is not a UEFI program for this machine.
    Foreign,
    /// It contradicts itself or the format.
    Malformed,
    /// One of its sections is both writable and executable.
    WritableCode,
    /// It has more sections than there is room for.
    TooMany,
}

/// How the pages of a part may be used. All of them can be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    /// Only read.
    Constants,
    /// Written.
    Data,
    /// Executed.
    Code,
}

/// The headers or a section.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Part {
    /// Where its bytes are in the file.
    pub source: u64,
    /// How many the file gives. The rest of its pages is zero.
    pub length: u64,
    /// Its first page, counted from the start of the program.
    pub first: u64,
    /// How many pages it has.
    pub pages: u64,
    /// How they may be used.
    pub access: Access,
}

/// What comes next in the table of relocations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Next {
    /// The 8 bytes at this offset in the program hold an address, which has to grow by how
    /// far the program is from where it was linked for.
    Word(u64),
    /// The table ends.
    Finished,
    /// The table is not in the format, or names a word outside the program.
    Malformed,
}

/// A program that was not refused.
#[derive(Debug)]
pub struct Program<'f, 'w, const W: usize> {
    file: &'f [u8],
    words: &'w mut [u64; W],
}

/// Reads a program's headers and sections. What the words held does not matter.
///
/// # Errors
///
/// The file is not a program that may run here.
pub fn open<'f, 'w, const W: usize>(
    file: &'f [u8],
    words: &'w mut [u64; W],
) -> Result<Program<'f, 'w, W>, Refusal> {
    const {
        assert!(OWN <= W && size_of::<usize>() == size_of::<u64>());
    }
    let (n, p) = (file.len() as u64, words.as_mut_ptr());
    // SAFETY: the core loads only from the `n` bytes and touches only the `W` words, of which
    // there are 32 or more. Both facts are proved in Lean. The two cannot overlap, and nothing
    // keeps either pointer.
    unsafe { linked::lean_boot_loader_open(n, W as u64, file.as_ptr(), p) };
    match words.first() {
        Some(0) => Ok(Program { file, words }),
        Some(1) => Err(Refusal::Foreign),
        Some(3) => Err(Refusal::WritableCode),
        Some(4) => Err(Refusal::TooMany),
        _ => Err(Refusal::Malformed),
    }
}

impl<const W: usize> Program<'_, '_, W> {
    /// One of the first words.
    const fn read<const I: usize>(&self) -> u64 {
        const {
            assert!(I < OWN && OWN <= W);
        }
        #[allow(clippy::indexing_slicing)]
        self.words[I]
    }

    /// How many pages it takes.
    #[must_use]
    pub const fn pages(&self) -> u64 {
        self.read::<1>()
    }

    /// Where to start it, counted from its start.
    #[must_use]
    pub const fn entry(&self) -> u64 {
        self.read::<2>()
    }

    /// The address it was linked for.
    #[must_use]
    pub const fn base(&self) -> u64 {
        self.read::<3>()
    }

    /// Its kind: 10 for an application, 11 for a driver that lives until boot services end.
    #[must_use]
    pub const fn subsystem(&self) -> u64 {
        self.read::<4>()
    }

    /// It has to start at a multiple of so many pages. 0 is as good as 1.
    #[must_use]
    pub const fn align(&self) -> u64 {
        self.read::<14>()
    }

    /// The headers and the sections, in the order of their addresses.
    pub fn parts(&self) -> impl Iterator<Item = Part> {
        let (rows, _) = self
            .words
            .get(OWN..)
            .unwrap_or_default()
            .as_chunks::<EACH>();
        let count = usize::try_from(self.read::<5>()).unwrap_or(0);
        rows.iter()
            .take(count)
            .map(|&[source, length, first, use_]| Part {
                source,
                length,
                first,
                pages: use_ >> 2,
                access: match use_ & 3 {
                    1 => Access::Data,
                    2 => Access::Code,
                    _ => Access::Constants,
                },
            })
    }

    /// The next word to relocate. After an answer that is no word, every answer is the same.
    pub fn next_word(&mut self) -> Next {
        let (n, p) = (self.file.len() as u64, self.words.as_mut_ptr());
        // SAFETY: as in `open`. These are the bytes that were opened, and only these two calls
        // have written the words since.
        unsafe { linked::lean_boot_loader_next(n, W as u64, self.file.as_ptr(), p) };
        match self.read::<0>() {
            0 => Next::Word(self.read::<13>()),
            1 => Next::Finished,
            _ => Next::Malformed,
        }
    }
}
