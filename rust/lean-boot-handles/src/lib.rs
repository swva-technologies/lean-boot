// SPDX-License-Identifier: MIT
//! Handles, and the protocols that are installed on them.
//!
//! The table is kept by Lean code, `LeanBoot.Core.Handles`, that `build.rs` compiles and
//! links. It is proved to do what `LeanBoot.Spec.Handles` says, and so to keep every promise
//! of `LeanBoot.Handles.Promise`: a handle is a number that is given once, so one that was
//! closed never means another. This crate decides nothing: it holds the words of the table
//! and gives the answers types.
//!
//! The proof is about words that only these calls have written. [`Table`] holds the caller to
//! that.

#![no_std]
#![allow(unsafe_code)]

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// Words the core keeps for itself, before those of the entries.
const OWN: usize = 32;
/// Words of one entry.
const EACH: usize = 4;

/// How many entries the firmware keeps room for.
pub const ENTRIES: usize = 512;

/// How many words a table of this many entries needs.
#[must_use]
pub const fn words(entries: usize) -> usize {
    OWN.saturating_add(EACH.saturating_mul(entries))
}

/// Names a protocol: the two halves of an `EFI_GUID`, as little-endian numbers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Protocol(pub u64, pub u64);

/// Why a call is refused. Nothing has changed then.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The handle is not one that is open.
    Unknown,
    /// The handle has no such protocol, or not with this interface.
    Missing,
    /// The handle has this protocol already.
    Taken,
    /// The table is full.
    Full,
}

/// A protocol on a handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    /// The handle.
    pub handle: u64,
    /// The protocol.
    pub protocol: Protocol,
    /// The address of its functions, or whatever else the installer gave.
    pub interface: u64,
}

/// The table.
#[derive(Debug)]
pub struct Table<'w, const W: usize>(&'w mut [u64; W]);

// Each call below keeps these promises, which its `SAFETY` comment refers to.
//
// The core touches only the `W` words, of which there are 32 or more, and any of its calls
// may be made on any words. Both facts are proved in Lean. It keeps no pointer, and nobody
// else can reach the words meanwhile.

impl<'w, const W: usize> Table<'w, W> {
    /// An empty table, in words that may hold anything.
    pub fn new(words: &'w mut [u64; W]) -> Self {
        let mut table = Self(words);
        let (w, p) = table.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_handles_start(w, p) };
        table
    }

    /// How many words there are, and a pointer to them. There are always enough for the core.
    fn give(&mut self) -> (u64, *mut u64) {
        const {
            assert!(OWN <= W && size_of::<usize>() == size_of::<u64>());
        }
        (W as u64, self.0.as_mut_ptr())
    }

    /// One of the first words.
    const fn read<const I: usize>(&self) -> u64 {
        const {
            assert!(I < OWN && OWN <= W);
        }
        #[allow(clippy::indexing_slicing)]
        self.0[I]
    }

    /// The reply the core has left: a handle or an interface, where one was asked for.
    const fn reply(&self) -> Result<u64, Refusal> {
        match self.read::<0>() {
            0 => Ok(self.read::<1>()),
            1 => Err(Refusal::Unknown),
            2 => Err(Refusal::Missing),
            3 => Err(Refusal::Taken),
            _ => Err(Refusal::Full),
        }
    }

    /// Makes a new handle with one protocol on it, and answers with the handle.
    ///
    /// # Errors
    ///
    /// The table is full.
    pub fn create(&mut self, protocol: Protocol, interface: u64) -> Result<u64, Refusal> {
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_handles_create(w, protocol.0, protocol.1, interface, p) };
        self.reply()
    }

    /// Puts one more protocol on a handle.
    ///
    /// # Errors
    ///
    /// The handle is not open or has the protocol already, or the table is full.
    pub fn install(&mut self, handle: u64, id: Protocol, interface: u64) -> Result<(), Refusal> {
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_handles_install(w, handle, id.0, id.1, interface, p) };
        self.reply().map(drop)
    }

    /// Takes a protocol from a handle. The last one closes the handle for good.
    ///
    /// # Errors
    ///
    /// The handle is not open, or has no such protocol with this interface.
    pub fn uninstall(&mut self, handle: u64, id: Protocol, interface: u64) -> Result<(), Refusal> {
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_handles_uninstall(w, handle, id.0, id.1, interface, p) };
        self.reply().map(drop)
    }

    /// Gives a protocol on a handle another interface.
    ///
    /// # Errors
    ///
    /// The handle is not open, or has no such protocol with the old interface.
    pub fn replace(
        &mut self,
        handle: u64,
        id: Protocol,
        old: u64,
        new: u64,
    ) -> Result<(), Refusal> {
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_handles_replace(w, handle, id.0, id.1, old, new, p) };
        self.reply().map(drop)
    }

    /// The interface of a protocol on a handle.
    ///
    /// # Errors
    ///
    /// The handle is not open, or has no such protocol.
    pub fn find(&mut self, handle: u64, id: Protocol) -> Result<u64, Refusal> {
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_handles_find(w, handle, id.0, id.1, p) };
        self.reply()
    }

    /// Every protocol on every handle, the oldest first.
    pub fn entries(&self) -> impl Iterator<Item = Entry> {
        let (rows, _) = self.0.get(OWN..).unwrap_or_default().as_chunks::<EACH>();
        let count = usize::try_from(self.read::<2>()).unwrap_or(0);
        rows.iter()
            .take(count)
            .map(|&[handle, a, b, interface]| Entry {
                handle,
                protocol: Protocol(a, b),
                interface,
            })
    }

    /// Whether a handle is open.
    #[must_use]
    pub fn is_open(&self, handle: u64) -> bool {
        self.entries().any(|entry| entry.handle == handle)
    }
}
