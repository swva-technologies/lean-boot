// SPDX-License-Identifier: MIT
//! Replays the vectors that `HandleVectors.lean` prints: the lives of tables of handles, with
//! the specification's answer to each call and what the table holds after it.

use lean_boot_handles::{ENTRIES, Entry, Protocol, Refusal, Table, words};

use crate::replay::{Failure, Numbers};

/// The vectors, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/handles.vectors"));
/// The fewest answers that must be compared.
const FEWEST: usize = 15_000;

/// What a table needs to live in: words for the linked one, rows for the one in Rust.
pub(crate) struct Space {
    /// Words that hold anything.
    pub(crate) words: [u64; words(ENTRIES)],
    /// Rows that hold anything.
    pub(crate) rows: [Entry; ENTRIES],
}

impl Space {
    /// What it holds must not matter.
    pub(crate) const fn new() -> Self {
        const NONE: Entry = Entry {
            handle: 0x5a5a,
            protocol: Protocol(0x5a5a, 0x5a5a),
            interface: 0x5a5a,
        };
        Self {
            words: [0x5a5a_5a5a_5a5a_5a5a; _],
            rows: [NONE; _],
        }
    }
}

/// The calls on a table.
pub(crate) trait Calls {
    /// Makes a handle.
    fn create(&mut self, id: Protocol, interface: u64) -> Result<u64, Refusal>;
    /// Puts a protocol on a handle.
    fn install(&mut self, handle: u64, id: Protocol, interface: u64) -> Result<(), Refusal>;
    /// Takes one from a handle.
    fn uninstall(&mut self, handle: u64, id: Protocol, interface: u64) -> Result<(), Refusal>;
    /// Changes the interface of one.
    fn replace(&mut self, handle: u64, id: Protocol, old: u64, new: u64) -> Result<(), Refusal>;
    /// The interface of one.
    fn find(&mut self, handle: u64, id: Protocol) -> Result<u64, Refusal>;
    /// All of them.
    fn entries(&self) -> impl Iterator<Item = Entry>;
}

/// A table to replay.
pub(crate) trait Handles {
    /// Its calls.
    type Table<'s, const W: usize, const N: usize>: Calls;
    /// An empty table with room for `N` entries, which take `W` words.
    fn start<const W: usize, const N: usize>(space: &mut Space) -> Option<Self::Table<'_, W, N>>;
}

/// The linked table.
pub(crate) struct Linked;

impl Handles for Linked {
    type Table<'s, const W: usize, const N: usize> = Table<'s, W>;
    fn start<const W: usize, const N: usize>(space: &mut Space) -> Option<Table<'_, W>> {
        space.words.first_chunk_mut().map(Table::new)
    }
}

/// Makes a table's own functions those of the trait.
macro_rules! replayed {
    ($table:ident) => {
        impl<const N: usize> Calls for $table<'_, N> {
            fn create(&mut self, id: Protocol, interface: u64) -> Result<u64, Refusal> {
                Self::create(self, id, interface)
            }
            fn install(&mut self, h: u64, id: Protocol, interface: u64) -> Result<(), Refusal> {
                Self::install(self, h, id, interface)
            }
            fn uninstall(&mut self, h: u64, id: Protocol, interface: u64) -> Result<(), Refusal> {
                Self::uninstall(self, h, id, interface)
            }
            fn replace(&mut self, h: u64, id: Protocol, old: u64, new: u64) -> Result<(), Refusal> {
                Self::replace(self, h, id, old, new)
            }
            fn find(&mut self, h: u64, id: Protocol) -> Result<u64, Refusal> {
                Self::find(self, h, id)
            }
            fn entries(&self) -> impl Iterator<Item = Entry> {
                Self::entries(self)
            }
        }
    };
}
pub(crate) use replayed;

replayed!(Table);

/// The number of a refusal.
const fn status(refusal: Refusal) -> u64 {
    match refusal {
        Refusal::Unknown => 1,
        Refusal::Missing => 2,
        Refusal::Taken => 3,
        Refusal::Full => 4,
    }
}

/// The number of entries, and a checksum of them.
fn look(table: &impl Calls) -> [u64; 2] {
    let (mut count, mut sum): (u64, u64) = (0, 0);
    for entry in table.entries() {
        count = count.saturating_add(1);
        let Protocol(a, b) = entry.protocol;
        for number in [entry.handle, a, b, entry.interface] {
            sum = (sum.rotate_left(5) ^ number).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
    }
    [count, sum]
}

/// Compares a table's answers with the specification's. Returns how many agreed.
pub(crate) fn replay<H: Handles>(space: &mut Space) -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let mut agreed = 0;
    if vectors.next::<usize>()? != ENTRIES {
        return Err(Failure::Malformed);
    }
    loop {
        match vectors.next::<u64>()? {
            0 => {}
            7 => break,
            _ => return Err(Failure::Malformed),
        }
        match vectors.next::<usize>()? {
            1 => live::<H, { words(1) }, 1>(&mut vectors, &mut agreed, space)?,
            6 => live::<H, { words(6) }, 6>(&mut vectors, &mut agreed, space)?,
            24 => live::<H, { words(24) }, 24>(&mut vectors, &mut agreed, space)?,
            ENTRIES => {
                live::<H, { words(ENTRIES) }, ENTRIES>(&mut vectors, &mut agreed, space)?;
            }
            _ => return Err(Failure::Malformed),
        }
    }
    if agreed < FEWEST || vectors.any_left() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}

/// Replays one life of a table with room for `N` entries.
fn live<H: Handles, const W: usize, const N: usize>(
    vectors: &mut Numbers,
    agreed: &mut usize,
    space: &mut Space,
) -> Result<(), Failure> {
    let mut table = H::start::<W, N>(space).ok_or(Failure::Malformed)?;
    loop {
        let call = vectors.next::<u64>()?;
        let handle = match call {
            1 => 0,
            2..=5 => vectors.next()?,
            6 => return Ok(()),
            _ => return Err(Failure::Malformed),
        };
        let id = Protocol(vectors.next()?, vectors.next()?);
        let answer = match call {
            1 => table.create(id, vectors.next()?),
            2 => table.install(handle, id, vectors.next()?).map(|()| 0),
            3 => table.uninstall(handle, id, vectors.next()?).map(|()| 0),
            4 => {
                let (old, new) = (vectors.next()?, vectors.next()?);
                table.replace(handle, id, old, new).map(|()| 0)
            }
            _ => table.find(handle, id),
        };
        let answer = answer.map_or_else(|refusal| [status(refusal), 0], |value| [0, value]);
        let expected: [u64; 2] = [vectors.next()?, vectors.next()?];
        let shown: [u64; 2] = [vectors.next()?, vectors.next()?];
        if answer != expected || look(&table) != shown {
            return Err(Failure::Differs(*agreed));
        }
        *agreed = agreed.saturating_add(1);
    }
}
