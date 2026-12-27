// SPDX-License-Identifier: MIT
//! Replays the vectors that `MemoryVectors.lean` prints: the lives of memory maps, with the
//! specification's answer to each call and what the map shows after it.

use lean_boot_memory::{ENTRIES, Entry, Kind, Map, Place, Refusal, Start, words};

use crate::replay::{Failure, Numbers};
use crate::written_memory;

/// The vectors, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/memory.vectors"));
/// The fewest answers that must be compared.
const FEWEST: usize = 15_000;

/// What a map needs to live in: words for the linked one, runs for the one in Rust.
pub(crate) struct Space {
    /// Words that hold anything.
    pub(crate) words: [u64; words(ENTRIES)],
    /// Runs that hold anything.
    pub(crate) runs: [written_memory::Run; ENTRIES],
}

impl Space {
    /// What it holds must not matter.
    pub(crate) const fn new() -> Self {
        Self {
            words: [0x5a5a_5a5a_5a5a_5a5a; _],
            runs: [written_memory::Run::NONE; _],
        }
    }
}

/// A map that is being set up.
pub(crate) trait Prepare: Sized {
    /// The map when it is ready.
    type Ready: Calls;
    /// Adds a range of RAM.
    fn add(self, start: u64, length: u64) -> Result<Self, Refusal>;
    /// Takes a range for the firmware.
    fn take(self, start: u64, length: u64, kind: Kind) -> Result<Self, Refusal>;
    /// The map, ready.
    fn done(self) -> Self::Ready;
}

/// The calls that programs make, and what they see.
pub(crate) trait Calls {
    /// `AllocatePages`.
    fn allocate_pages(&mut self, kind: Kind, place: Place, count: u64) -> Result<u64, Refusal>;
    /// `FreePages`.
    fn free_pages(&mut self, address: u64, count: u64) -> Result<(), Refusal>;
    /// `AllocatePool`.
    fn allocate_pool(&mut self, kind: Kind, bytes: u64) -> Result<u64, Refusal>;
    /// `FreePool`.
    fn free_pool(&mut self, address: u64) -> Result<(), Refusal>;
    /// `ExitBootServices`.
    fn exit(&mut self, key: u64) -> Result<(), Refusal>;
    /// How many entries there are.
    fn count(&self) -> u64;
    /// The map key.
    fn key(&self) -> u64;
    /// An entry.
    fn entry(&mut self, i: u64) -> Option<Entry>;
}

/// A memory map to replay.
pub(crate) trait Maps {
    /// How it is set up.
    type Prepare<'s, const W: usize, const N: usize>: Prepare;
    /// An empty map with room for `N` entries, which take `W` words.
    fn start<const W: usize, const N: usize>(space: &mut Space) -> Option<Self::Prepare<'_, W, N>>;
}

/// The linked map.
pub(crate) struct Linked;

impl Maps for Linked {
    type Prepare<'s, const W: usize, const N: usize> = Start<'s, W>;
    fn start<const W: usize, const N: usize>(space: &mut Space) -> Option<Start<'_, W>> {
        space.words.first_chunk_mut().map(Start::new)
    }
}

/// Makes a map's own functions those of the traits.
macro_rules! replayed {
    ($start:ident, $map:ident, $size:ident) => {
        impl<'s, const $size: usize> Prepare for $start<'s, $size> {
            type Ready = $map<'s, $size>;
            fn add(self, start: u64, length: u64) -> Result<Self, Refusal> {
                Self::add(self, start, length)
            }
            fn take(self, start: u64, length: u64, kind: Kind) -> Result<Self, Refusal> {
                Self::take(self, start, length, kind)
            }
            fn done(self) -> Self::Ready {
                Self::done(self)
            }
        }
        impl<const $size: usize> Calls for $map<'_, $size> {
            fn allocate_pages(
                &mut self,
                kind: Kind,
                place: Place,
                count: u64,
            ) -> Result<u64, Refusal> {
                Self::allocate_pages(self, kind, place, count)
            }
            fn free_pages(&mut self, address: u64, count: u64) -> Result<(), Refusal> {
                Self::free_pages(self, address, count)
            }
            fn allocate_pool(&mut self, kind: Kind, bytes: u64) -> Result<u64, Refusal> {
                Self::allocate_pool(self, kind, bytes)
            }
            fn free_pool(&mut self, address: u64) -> Result<(), Refusal> {
                Self::free_pool(self, address)
            }
            fn exit(&mut self, key: u64) -> Result<(), Refusal> {
                Self::exit(self, key)
            }
            fn count(&self) -> u64 {
                Self::count(self)
            }
            fn key(&self) -> u64 {
                Self::key(self)
            }
            fn entry(&mut self, i: u64) -> Option<Entry> {
                Self::entry(self, i)
            }
        }
    };
}
pub(crate) use replayed;

replayed!(Start, Map, W);

/// The number of a refusal.
const fn status(refusal: Refusal) -> u64 {
    match refusal {
        Refusal::InvalidParameter => 1,
        Refusal::OutOfResources => 2,
        Refusal::NotFound => 3,
        Refusal::Ended => 4,
    }
}

/// Reads the expected answer to a call, and says whether this one is it.
pub(crate) fn agrees(vectors: &mut Numbers, answer: Result<u64, Refusal>) -> Result<bool, Failure> {
    let expected: [u64; 2] = [vectors.next()?, vectors.next()?];
    let answer = answer.map_or_else(|refusal| [status(refusal), 0], |address| [0, address]);
    Ok(answer == expected)
}

/// Reads what the map should show, and says whether it does.
fn shows(vectors: &mut Numbers, map: &mut impl Calls) -> Result<bool, Failure> {
    let expected: [u64; 3] = [vectors.next()?, vectors.next()?, vectors.next()?];
    let mut all = true;
    let entries = (0..map.count()).map_while(|i| {
        let entry = map.entry(i);
        all &= entry.is_some();
        entry
    });
    let sum = sum(entries);
    let past = map.entry(map.count()).is_none();
    Ok(all && past && [map.key(), map.count(), sum] == expected)
}

/// The checksum of what the entries of a map show.
pub(crate) fn sum(entries: impl Iterator<Item = Entry>) -> u64 {
    let mut sum: u64 = 0;
    for entry in entries {
        let kind = u64::from(entry.kind.0);
        for number in [kind, entry.start, entry.pages, entry.attributes] {
            sum = (sum.rotate_left(5) ^ number).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
    }
    sum
}

/// Compares a map's answers with the specification's. Returns how many agreed.
pub(crate) fn replay<M: Maps>(space: &mut Space) -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let mut agreed = 0;
    if vectors.next::<usize>()? != ENTRIES {
        return Err(Failure::Malformed);
    }
    loop {
        match vectors.next::<u64>()? {
            0 => {}
            10 => break,
            _ => return Err(Failure::Malformed),
        }
        match vectors.next::<usize>()? {
            3 => live::<M, { words(3) }, 3>(&mut vectors, &mut agreed, space)?,
            6 => live::<M, { words(6) }, 6>(&mut vectors, &mut agreed, space)?,
            24 => live::<M, { words(24) }, 24>(&mut vectors, &mut agreed, space)?,
            ENTRIES => {
                live::<M, { words(ENTRIES) }, ENTRIES>(&mut vectors, &mut agreed, space)?;
            }
            _ => return Err(Failure::Malformed),
        }
    }
    if agreed < FEWEST || vectors.any_left() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}

/// Replays one life of a map with room for `N` entries.
fn live<M: Maps, const W: usize, const N: usize>(
    vectors: &mut Numbers,
    agreed: &mut usize,
    space: &mut Space,
) -> Result<(), Failure> {
    let mut start = M::start::<W, N>(space).ok_or(Failure::Malformed)?;
    let mut check = |same: bool| {
        if !same {
            return Err(Failure::Differs(*agreed));
        }
        *agreed = agreed.saturating_add(1);
        Ok(())
    };
    let mut map = loop {
        let next = match vectors.next::<u64>()? {
            1 => start.add(vectors.next()?, vectors.next()?),
            2 => start.take(vectors.next()?, vectors.next()?, Kind(vectors.next()?)),
            3 => break start.done(),
            _ => return Err(Failure::Malformed),
        };
        check(agrees(vectors, next.as_ref().map(|_| 0).map_err(|&e| e))?)?;
        // A life ends where setting up is refused.
        match next {
            Ok(next) => start = next,
            Err(_) => return Ok(()),
        }
    };
    check(shows(vectors, &mut map)?)?;
    loop {
        let answer = match vectors.next::<u64>()? {
            4 => {
                let kind = Kind(vectors.next()?);
                let place = Place {
                    mode: vectors.next()?,
                    address: vectors.next()?,
                };
                map.allocate_pages(kind, place, vectors.next()?)
            }
            5 => map.free_pages(vectors.next()?, vectors.next()?).map(|()| 0),
            6 => map.allocate_pool(Kind(vectors.next()?), vectors.next()?),
            7 => map.free_pool(vectors.next()?).map(|()| 0),
            8 => map.exit(vectors.next()?).map(|()| 0),
            9 => return Ok(()),
            _ => return Err(Failure::Malformed),
        };
        let right = agrees(vectors, answer)?;
        check(shows(vectors, &mut map)? && right)?;
    }
}
