// SPDX-License-Identifier: MIT
//! The guest's memory: whose each page is, and what for.
//!
//! The map is kept by Lean code, `LeanBoot.MemoryMap.Impl`, that `build.rs` compiles and
//! links. It is proved to do what `LeanBoot.MemoryMap.Spec` says, and so to keep every
//! promise of `LeanBoot.MemoryMap.Promise`: no memory is given out twice, the entries cover
//! exactly the RAM, and an old map key changes nothing. This crate decides nothing: it
//! holds the words of the map and gives the answers types.
//!
//! [`Memory`] puts small blocks of the pool together in pages, with Cada's proved heap.
//!
//! The proof is about words that only these calls have written, first those that set up the
//! map and then those that programs make. [`Start`] and [`Map`] hold the caller to that.
//! Another allocator can take this one's place behind the same two types.

#![no_std]
#![allow(unsafe_code)]

use core::fmt;

mod small;

pub use small::{HEAP_WORDS, HeapWords, Memory, REGION, REGIONS, SMALL};

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// Words the core keeps for itself, before those of the entries.
const OWN: usize = 32;
/// Words of one entry.
const EACH: usize = 4;

/// How many entries the firmware keeps room for.
pub const ENTRIES: usize = 1024;

/// How many words a map of this many entries needs.
#[must_use]
pub const fn words(entries: usize) -> usize {
    OWN.saturating_add(EACH.saturating_mul(entries))
}

/// What memory is for: an `EFI_MEMORY_TYPE`. Any number can be asked with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Kind(pub u32);

impl Kind {
    /// `EfiReservedMemoryType`.
    pub const RESERVED: Self = Self(0);
    /// `EfiLoaderCode`.
    pub const LOADER_CODE: Self = Self(1);
    /// `EfiLoaderData`.
    pub const LOADER_DATA: Self = Self(2);
    /// `EfiBootServicesCode`.
    pub const BOOT_CODE: Self = Self(3);
    /// `EfiBootServicesData`.
    pub const BOOT_DATA: Self = Self(4);
    /// `EfiRuntimeServicesCode`.
    pub const RUNTIME_CODE: Self = Self(5);
    /// `EfiRuntimeServicesData`.
    pub const RUNTIME_DATA: Self = Self(6);
    /// `EfiConventionalMemory`: free.
    pub const FREE: Self = Self(7);
    /// `EfiACPIReclaimMemory`.
    pub const ACPI_RECLAIM: Self = Self(9);
    /// `EfiACPIMemoryNVS`.
    pub const ACPI_NVS: Self = Self(10);
}

impl fmt::Display for Kind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match *self {
            Self::RESERVED => "reserved",
            Self::LOADER_CODE => "loader code",
            Self::LOADER_DATA => "loader data",
            Self::BOOT_CODE => "boot code",
            Self::BOOT_DATA => "boot data",
            Self::RUNTIME_CODE => "runtime code",
            Self::RUNTIME_DATA => "runtime data",
            Self::FREE => "free",
            Self::ACPI_RECLAIM => "ACPI tables",
            Self::ACPI_NVS => "ACPI storage",
            Self(number) => return write!(f, "kind {number:#x}"),
        })
    }
}

/// Where a program wants its pages: an `EFI_ALLOCATE_TYPE` and an address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    /// The number of an `EFI_ALLOCATE_TYPE`. Any number can be asked with.
    pub mode: u32,
    /// The address, for the modes that use one.
    pub address: u64,
}

impl Place {
    /// `AllocateAnyPages`.
    pub const ANY: Self = Self {
        mode: 0,
        address: 0,
    };

    /// `AllocateMaxAddress`: no byte is above the address.
    #[must_use]
    pub const fn below(address: u64) -> Self {
        Self { mode: 1, address }
    }

    /// `AllocateAddress`: at the address.
    #[must_use]
    pub const fn exactly(address: u64) -> Self {
        Self { mode: 2, address }
    }
}

/// Why a call is refused. Nothing has changed then.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The call makes no sense.
    InvalidParameter,
    /// There is not enough free memory, or the map is full.
    OutOfResources,
    /// The pages are not free, or were not given out.
    NotFound,
    /// Boot services have ended.
    Ended,
}

/// Pages that lie together and are for the same thing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    /// What they are for.
    pub kind: Kind,
    /// The address of the first.
    pub start: u64,
    /// How many there are, of 4 KiB each.
    pub pages: u64,
    /// `EFI_MEMORY_WB`, and `EFI_MEMORY_RUNTIME` for what stays the firmware's.
    pub attributes: u64,
}

/// The words of a map, and the calls on them.
#[derive(Debug)]
struct Words<'w, const W: usize>(&'w mut [u64; W]);

impl<const W: usize> Words<'_, W> {
    /// How many there are, and a pointer to them. There are always enough for the core.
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

    /// The reply the core has left: an address, or 0 if none was given out.
    const fn reply(&self) -> Result<u64, Refusal> {
        match self.read::<0>() {
            0 => Ok(self.read::<1>()),
            1 => Err(Refusal::InvalidParameter),
            2 => Err(Refusal::OutOfResources),
            3 => Err(Refusal::NotFound),
            _ => Err(Refusal::Ended),
        }
    }
}

// Each call below keeps these promises, which its `SAFETY` comment refers to.
//
// The core touches only the `W` words, of which there are 32 or more, and any of its calls
// may be made on any words. Both facts are proved in Lean. It keeps no pointer, and nobody
// else can reach the words meanwhile.

/// A map that is being set up. A call that is refused gives no map back.
#[derive(Debug)]
pub struct Start<'w, const W: usize>(Words<'w, W>);

impl<'w, const W: usize> Start<'w, W> {
    /// An empty map, in words that may hold anything.
    pub fn new(words: &'w mut [u64; W]) -> Self {
        let mut words = Words(words);
        let (w, p) = words.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_memory_start(w, p) };
        Self(words)
    }

    /// Adds the whole pages in a range of RAM, as free memory.
    ///
    /// # Errors
    ///
    /// The range overlaps RAM that was added before, or the map is full.
    pub fn add(mut self, start: u64, length: u64) -> Result<Self, Refusal> {
        let (w, p) = self.0.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_memory_add(w, start, length, p) };
        self.0.reply().map(|_| self)
    }

    /// Takes every page of RAM that a range touches for the firmware, for good. Pages that
    /// were taken before keep their kind.
    ///
    /// # Errors
    ///
    /// The kind is free memory, runtime memory or none that there is, or the map is full.
    pub fn take(mut self, start: u64, length: u64, kind: Kind) -> Result<Self, Refusal> {
        let (w, p) = self.0.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_memory_take(w, start, length, u64::from(kind.0), p) };
        self.0.reply().map(|_| self)
    }

    /// The map, ready for programs.
    #[must_use]
    pub const fn done(self) -> Map<'w, W> {
        Map(self.0)
    }
}

/// The memory of a guest while its boot services run.
#[derive(Debug)]
pub struct Map<'w, const W: usize>(Words<'w, W>);

impl<const W: usize> Map<'_, W> {
    /// Gives out pages, and answers with their address.
    ///
    /// # Errors
    ///
    /// There are no such pages, or the call makes no sense.
    pub fn allocate_pages(&mut self, kind: Kind, place: Place, count: u64) -> Result<u64, Refusal> {
        let (w, p) = self.0.give();
        let (kind, mode) = (u64::from(kind.0), u64::from(place.mode));
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_memory_allocate_pages(w, kind, mode, place.address, count, p) };
        self.0.reply()
    }

    /// Takes back pages that [`Self::allocate_pages`] gave out: any part of them, or exactly
    /// what was asked for if their kind is one that comes in frames of 64 KiB.
    ///
    /// # Errors
    ///
    /// They were not given out, or taking back only a part would divide a frame or need an
    /// entry that the map has no room for.
    pub fn free_pages(&mut self, address: u64, count: u64) -> Result<(), Refusal> {
        let (w, p) = self.0.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_memory_free_pages(w, address, count, p) };
        self.0.reply().map(drop)
    }

    /// Gives out a block of this many bytes, and answers with its address.
    ///
    /// # Errors
    ///
    /// There is no room for it, or a program may not ask for this kind.
    pub fn allocate_pool(&mut self, kind: Kind, bytes: u64) -> Result<u64, Refusal> {
        let (w, p) = self.0.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_memory_allocate_pool(w, u64::from(kind.0), bytes, p) };
        self.0.reply()
    }

    /// Takes back a block that [`Self::allocate_pool`] gave out.
    ///
    /// # Errors
    ///
    /// No block starts at this address.
    pub fn free_pool(&mut self, address: u64) -> Result<(), Refusal> {
        let (w, p) = self.0.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_memory_free_pool(w, address, p) };
        self.0.reply().map(drop)
    }

    /// Ends boot services. Every later call is refused.
    ///
    /// # Errors
    ///
    /// The key is not the map's, because the map has changed since it was read.
    pub fn exit(&mut self, key: u64) -> Result<(), Refusal> {
        let (w, p) = self.0.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_memory_exit(w, key, p) };
        self.0.reply().map(drop)
    }

    /// Whether boot services have ended.
    #[must_use]
    pub const fn ended(&self) -> bool {
        self.0.read::<4>() != 0
    }

    /// How many entries the map has.
    #[must_use]
    pub const fn count(&self) -> u64 {
        self.0.read::<2>()
    }

    /// The map key. It goes up whenever the map changes.
    #[must_use]
    pub const fn key(&self) -> u64 {
        self.0.read::<3>()
    }

    /// An entry of the map, in order of address.
    pub fn entry(&mut self, i: u64) -> Option<Entry> {
        let (w, p) = self.0.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_memory_entry(w, i, p) };
        self.0.reply().ok()?;
        Some(Entry {
            kind: Kind(u32::try_from(self.0.read::<8>()).ok()?),
            start: self.0.read::<9>(),
            pages: self.0.read::<10>(),
            attributes: self.0.read::<11>(),
        })
    }

    /// Every entry, in order of address.
    pub fn entries(&mut self) -> impl Iterator<Item = Entry> {
        (0..self.count()).map_while(|i| self.entry(i))
    }
}
