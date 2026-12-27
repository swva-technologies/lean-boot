// SPDX-License-Identifier: MIT
//! Replays the vectors that `BlockVectors.lean` prints: the lives of guests that ask for small
//! blocks, with the specification's answer to each call and what the map shows after it.

use lean_boot_blocks::{HeapWords, Memory};
use lean_boot_memory::{ENTRIES, Kind, Place, Start, words};

use crate::memory::{agrees, sum};
use crate::replay::{Failure, Numbers};

/// The vectors, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/blocks.vectors"));
/// The fewest answers that must be compared.
const FEWEST: usize = 3_500;
/// Where RAM starts.
const RAM: u64 = 0x4000_0000;

/// What a guest's memory is remembered in.
pub(crate) struct Space {
    /// For the map.
    map: [u64; words(ENTRIES)],
    /// For the regions.
    heaps: HeapWords,
}

impl Space {
    /// What it holds must not matter.
    pub(crate) const fn new() -> Self {
        Self {
            map: [0x5a5a_5a5a_5a5a_5a5a; _],
            heaps: [[0x5a5a_5a5a_5a5a_5a5a; _]; _],
        }
    }

    /// The memory of a guest with so much RAM.
    pub(crate) fn guest(&mut self, ram: u64) -> Option<Memory<'_, { words(ENTRIES) }>> {
        let map = Start::new(&mut self.map).add(RAM, ram).ok()?.done();
        Some(Memory::new(map, &mut self.heaps))
    }
}

/// Compares the answers with the specification's. Returns how many agreed.
pub(crate) fn replay(space: &mut Space) -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let mut agreed: usize = 0;
    loop {
        match vectors.next::<u64>()? {
            0 => {}
            10 => break,
            _ => return Err(Failure::Malformed),
        }
        let mut memory = space.guest(vectors.next()?).ok_or(Failure::Malformed)?;
        loop {
            let answer = match vectors.next::<u64>()? {
                4 => memory.allocate_pages(Kind(vectors.next()?), Place::ANY, vectors.next()?),
                5 => memory
                    .free_pages(vectors.next()?, vectors.next()?)
                    .map(|()| 0),
                6 => memory.allocate_pool(Kind(vectors.next()?), vectors.next()?),
                7 => memory.free_pool(vectors.next()?).map(|()| 0),
                8 => memory.exit(vectors.next()?).map(|()| 0),
                9 => break,
                _ => return Err(Failure::Malformed),
            };
            let right = agrees(&mut vectors, answer)?;
            let regions = memory.regions() == vectors.next::<usize>()?;
            let shown = [memory.key(), memory.count(), sum(memory.entries())];
            let same = shown == [vectors.next()?, vectors.next()?, vectors.next()?];
            if !(right && regions && same) {
                return Err(Failure::Differs(agreed));
            }
            agreed = agreed.saturating_add(1);
        }
    }
    if agreed < FEWEST || vectors.any_left() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}
