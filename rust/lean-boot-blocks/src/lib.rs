// SPDX-License-Identifier: MIT
//! The memory of a guest while its boot services run, with small blocks that share pages.
//!
//! A block of a page or less does not take an entry of the memory map of its own. It comes from a
//! *region*: one block of the map, in which Cada's proved heap finds room. A region is taken when a
//! small block of its kind has no place yet, and it stays until boot services end. Everything else
//! goes to the map.
//!
//! Which allocator a call is for is decided by Lean code, `LeanBoot.SmallBlocks.Impl`, that
//! `build.rs` compiles and links. This crate has the order in which the calls are made, and nothing
//! else. `LeanBoot.SmallBlocks.Spec` states the same order, and `LeanBoot.SmallBlocks.Theorems`
//! proves that the two allocators together keep every promise of `LeanBoot.MemoryMap.Promise`.

#![no_std]
#![allow(unsafe_code)]

use cada_heap::{Class, Config, Heap};
use cada_tree::Extent;
use lean_boot_memory::{Entry, Kind, Map, Place, Refusal};

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The base-2 logarithm of the bytes of a region.
const ORDER: u32 = 18;
/// The bytes of a region.
pub const REGION: u64 = 1 << ORDER;
/// How many regions there can be.
pub const REGIONS: usize = 8;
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

/// Whether a block of this kind and size comes from a region.
#[must_use]
pub fn shares(kind: Kind, bytes: u64) -> bool {
    // SAFETY: the call takes and returns numbers, and uses no memory.
    unsafe { linked::lean_boot_blocks_shares(kind.0.into(), bytes) == 1 }
}

/// Where an address is in the region that starts at `base`, if it is in it.
#[must_use]
pub fn offset(base: u64, address: u64) -> Option<u64> {
    // SAFETY: as in `shares`.
    let offset = unsafe { linked::lean_boot_blocks_offset(base, address) };
    (offset != u64::MAX).then_some(offset)
}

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
        if !self.map.ended()
            && shares(kind, bytes)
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
                    && let Some(offset) = offset(region.base, address)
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

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::arithmetic_side_effects)]
mod tests {
    extern crate std;
    use super::*;
    use lean_boot_memory::{ENTRIES, Start, words};
    use std::boxed::Box;
    use std::collections::BTreeSet;
    use std::vec::Vec;

    const WORDS: usize = words(ENTRIES);
    const RAM: u64 = 0x4000_0000;
    const DATA: Kind = Kind::LOADER_DATA;

    /// Runs a test in a guest with this much RAM.
    fn with(ram: u64, test: impl FnOnce(&mut Memory<'_, WORDS>)) {
        let mut map = [7; WORDS];
        let mut heaps: Box<HeapWords> = Box::new([[7; _]; _]);
        let map = Start::new(&mut map).add(RAM, ram).unwrap().done();
        test(&mut Memory::new(map, &mut heaps));
    }

    #[test]
    fn a_thousand_small_blocks_take_one_entry() {
        with(1 << 24, |memory| {
            let blocks: Vec<u64> = (0..1000)
                .map(|i| memory.allocate_pool(DATA, i % 200).unwrap())
                .collect();
            assert_eq!((memory.regions(), memory.count()), (1, 2));
            let once: BTreeSet<_> = blocks.iter().collect();
            assert_eq!(once.len(), blocks.len());
            assert!(blocks.iter().all(|block| block % ALIGN == 0));
            let key = memory.key();
            for block in blocks {
                assert_eq!(memory.free_pool(block), Ok(()));
                assert_eq!(memory.free_pool(block), Err(Refusal::InvalidParameter));
            }
            assert_eq!((memory.regions(), memory.key()), (1, key));
        });
    }

    #[test]
    fn a_region_is_of_one_kind_and_is_not_a_programs_to_free() {
        with(1 << 24, |memory| {
            let kinds = [DATA, Kind::BOOT_DATA, Kind::RESERVED];
            let blocks = kinds.map(|kind| memory.allocate_pool(kind, 100).unwrap());
            assert_eq!(memory.regions(), 3);
            for (kind, block) in kinds.into_iter().zip(blocks) {
                let holds = |e: &Entry| offset(e.start, block).is_some();
                assert_eq!(memory.entries().find(holds).unwrap().kind, kind);
                // The block is the first in its region.
                assert_eq!(memory.free_pages(block, 1), Err(Refusal::NotFound));
                assert_eq!(memory.free_pool(block + 8), Err(Refusal::InvalidParameter));
                assert_eq!(memory.free_pool(block), Ok(()));
                assert_eq!(memory.free_pool(block), Err(Refusal::InvalidParameter));
            }
        });
    }

    #[test]
    fn code_and_large_blocks_have_pages_of_their_own() {
        with(1 << 24, |memory| {
            for (kind, bytes) in [
                (Kind::LOADER_CODE, 1),
                (Kind::RUNTIME_DATA, 1),
                (DATA, 4097),
            ] {
                let block = memory.allocate_pool(kind, bytes).unwrap();
                assert_eq!((block % 4096, memory.regions()), (0, 0));
                assert_eq!(memory.free_pool(block), Ok(()));
            }
        });
    }

    #[test]
    fn the_map_serves_small_blocks_when_no_region_can_be_had() {
        // Less RAM than a region.
        with(1 << 16, |memory| {
            let block = memory.allocate_pool(DATA, 1).unwrap();
            assert_eq!(memory.regions(), 0);
            assert_eq!(memory.free_pool(block), Ok(()));
        });
        // More blocks than fit in every region: a page each, and 64 pages in a region.
        with(1 << 24, |memory| {
            let all: Vec<u64> = (0..REGIONS * 64 + 3)
                .map(|_| memory.allocate_pool(DATA, 4096).unwrap())
                .collect();
            assert_eq!(memory.regions(), REGIONS);
            for block in all {
                assert_eq!(memory.free_pool(block), Ok(()));
            }
        });
    }

    #[test]
    fn nothing_is_given_or_taken_after_the_end() {
        with(1 << 24, |memory| {
            let block = memory.allocate_pool(DATA, 1).unwrap();
            assert_eq!(memory.exit(memory.key()), Ok(()));
            assert_eq!(memory.allocate_pool(DATA, 1), Err(Refusal::Ended));
            assert_eq!(memory.free_pool(block), Err(Refusal::Ended));
        });
    }
}
