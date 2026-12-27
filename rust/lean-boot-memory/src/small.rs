// SPDX-License-Identifier: MIT
//! Small blocks of the pool, which share pages.
//!
//! A block of a page or less does not take an entry of the map of its own. It comes from a
//! *region*: one block of the map, in which Cada's proved heap finds room. A region is taken
//! when a small block of its kind has no place yet, and it stays until boot services end.
//! Everything else goes to the map.
//!
//! This file has the order in which the two proved allocators are called, and nothing else.
//! `LeanBoot.SmallBlocks.Spec` states the same order, and `LeanBoot.SmallBlocks.Theorems` proves
//! that the two together keep every promise of `LeanBoot.MemoryMap.Promise`.

use cada_heap::{Class, Config, Heap};
use cada_tree::Extent;

use crate::{Entry, Kind, Map, Place, Refusal};

/// The base-2 logarithm of the bytes of a region.
const ORDER: u32 = 18;
/// The bytes of a region.
pub const REGION: u64 = 1 << ORDER;
/// How many regions there can be.
pub const REGIONS: usize = 8;
/// The most bytes of a block that comes from a region: a page.
pub const SMALL: u64 = 4096;
/// Every small block starts at a multiple of this many bytes, and takes a multiple of it.
const ALIGN: u64 = 64;

/// A region as the heap sees it. All of its offsets are from the start of the region, which
/// the map puts on a page.
const CONFIG: Config<'static> = Config {
    roots: &[Extent {
        offset: 0,
        order: ORDER,
    }],
    page_order: 12,
    align_order: 12,
};

/// How many words the heap of one region needs.
pub const HEAP_WORDS: usize = match CONFIG.words() {
    Some(words) => words,
    None => 0,
};

/// The words of every heap.
pub type HeapWords = [[u64; HEAP_WORDS]; REGIONS];

/// A region that was taken.
#[derive(Debug)]
struct Region<'w> {
    /// What its blocks are for.
    kind: Kind,
    /// Its address.
    base: u64,
    /// Which of its bytes are given out.
    heap: Heap<'w>,
}

impl Region<'_> {
    /// Gives out a small block, if there is room.
    fn give(&mut self, bytes: u64) -> Option<u64> {
        let block = self.heap.alloc(bytes, ALIGN).ok()?;
        self.base.checked_add(block.offset)
    }
}

/// The words of a heap, or the region that uses them.
#[derive(Debug)]
enum Slot<'w> {
    /// No region yet.
    Idle(&'w mut [u64; HEAP_WORDS]),
    /// A region.
    Taken(Region<'w>),
    /// Neither, which happens only if the heap refused its words.
    Lost,
}

/// The memory of a guest while its boot services run, small blocks included.
#[derive(Debug)]
pub struct Memory<'w, const W: usize> {
    /// Every page.
    map: Map<'w, W>,
    /// The regions, in the order in which they were taken, and after them the idle words.
    slots: [Slot<'w>; REGIONS],
}

impl<'w, const W: usize> Memory<'w, W> {
    /// The memory that a map describes. What the words of the heaps hold does not matter.
    pub fn new(map: Map<'w, W>, words: &'w mut HeapWords) -> Self {
        let slots = words.each_mut().map(Slot::Idle);
        Self { map, slots }
    }

    /// `AllocatePages`, as [`Map::allocate_pages`] has it.
    ///
    /// # Errors
    ///
    /// Those of the map.
    pub fn allocate_pages(&mut self, kind: Kind, place: Place, count: u64) -> Result<u64, Refusal> {
        self.map.allocate_pages(kind, place, count)
    }

    /// `FreePages`, as [`Map::free_pages`] has it.
    ///
    /// # Errors
    ///
    /// Those of the map.
    pub fn free_pages(&mut self, address: u64, count: u64) -> Result<(), Refusal> {
        self.map.free_pages(address, count)
    }

    /// Gives out a block of this many bytes, and answers with its address.
    ///
    /// # Errors
    ///
    /// Those of the map.
    pub fn allocate_pool(&mut self, kind: Kind, bytes: u64) -> Result<u64, Refusal> {
        // Fedora's shim asks for all of its blocks as reserved memory. Code gets pages of its
        // own, since they are executable, and what a system may keep gets no more than it needs.
        let shares = matches!(kind, Kind::LOADER_DATA | Kind::BOOT_DATA | Kind::RESERVED);
        if shares
            && bytes <= SMALL
            && !self.map.ended()
            && let Some(block) = self.small(kind, bytes)
        {
            return Ok(block);
        }
        self.map.allocate_pool(kind, bytes)
    }

    /// Gives out a small block of a region: of the first that has room, or else of a new one.
    fn small(&mut self, kind: Kind, bytes: u64) -> Option<u64> {
        for slot in &mut self.slots {
            match slot {
                Slot::Taken(region) if region.kind == kind => {
                    if let Some(block) = region.give(bytes) {
                        return Some(block);
                    }
                }
                Slot::Taken(_) | Slot::Lost => {}
                Slot::Idle(_) => {
                    let base = self.map.allocate_pool(kind, REGION).ok()?;
                    let Slot::Idle(words) = core::mem::replace(slot, Slot::Lost) else {
                        return None;
                    };
                    let page = |_| Class {
                        slab_order: 12,
                        budget: 0,
                    };
                    let heap = Heap::start(words, &CONFIG, page).ok()?;
                    let mut region = Region { kind, base, heap };
                    let block = region.give(bytes);
                    *slot = Slot::Taken(region);
                    return block;
                }
            }
        }
        None
    }

    /// Takes back a block that [`Self::allocate_pool`] gave out.
    ///
    /// # Errors
    ///
    /// No block starts at this address.
    pub fn free_pool(&mut self, address: u64) -> Result<(), Refusal> {
        if !self.map.ended() {
            for slot in &mut self.slots {
                if let Slot::Taken(region) = slot
                    && let Some(offset) = address.checked_sub(region.base)
                    && offset < REGION
                {
                    // The region itself is not the program's to give back.
                    let freed = region.heap.free(offset);
                    return freed.map_err(|_| Refusal::InvalidParameter);
                }
            }
        }
        self.map.free_pool(address)
    }

    /// Ends boot services, as [`Map::exit`] has it.
    ///
    /// # Errors
    ///
    /// Those of the map.
    pub fn exit(&mut self, key: u64) -> Result<(), Refusal> {
        self.map.exit(key)
    }

    /// How many entries the map has.
    #[must_use]
    pub const fn count(&self) -> u64 {
        self.map.count()
    }

    /// The map key. It goes up whenever the map changes.
    #[must_use]
    pub const fn key(&self) -> u64 {
        self.map.key()
    }

    /// An entry of the map, in order of address.
    pub fn entry(&mut self, i: u64) -> Option<Entry> {
        self.map.entry(i)
    }

    /// Every entry, in order of address.
    pub fn entries(&mut self) -> impl Iterator<Item = Entry> {
        self.map.entries()
    }

    /// How many regions were taken.
    #[must_use]
    pub fn regions(&self) -> usize {
        let taken = |slot: &&Slot<'_>| matches!(slot, Slot::Taken(_));
        self.slots.iter().filter(taken).count()
    }
}
