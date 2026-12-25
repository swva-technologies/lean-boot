// SPDX-License-Identifier: MIT
//! Replays the vectors that `NameVectors.lean` prints: directories, corrupted ones, and the
//! specification's answers, with what each name of a list is compared with an entry's.

use lean_boot_names::{Names, Wanted};

use crate::partitions::Block;
use crate::replay::{Failure, Numbers};

/// The vectors, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/names.vectors"));
/// The fewest entries that must be compared.
const FEWEST: usize = 5000;
/// The most bytes of a directory.
const BYTES: usize = 1024;
/// The most characters of a name that is looked for, which is more than a name may have.
const LONGEST: usize = 256;
/// The names that are looked for.
const NAMES: usize = 17;

/// An entry as numbers: its slot, what it is, its first cluster, its size, and its times.
pub(crate) type Numbered = [u64; 7];

/// A reader of directories to replay.
pub(crate) trait Reads {
    /// Room for an entry.
    fn new() -> Self;
    /// Finds the next entry from a slot on.
    fn next(&mut self, directory: &[u8], wide: bool, wanted: Wanted, slot: u64) -> bool;
    /// What it says.
    fn numbers(&self) -> Numbered;
    /// Its long name.
    fn long(&self) -> impl Iterator<Item = u16>;
    /// Its short name.
    fn short(&self) -> impl Iterator<Item = u16>;
    /// Whether one of them is this name.
    fn is(&mut self, name: &[u16]) -> bool;
}

impl Reads for Names {
    fn new() -> Self {
        Self::new()
    }
    fn next(&mut self, directory: &[u8], wide: bool, wanted: Wanted, slot: u64) -> bool {
        self.next(directory, wide, wanted, slot)
    }
    fn numbers(&self) -> Numbered {
        let [made, written, read] = self.times();
        let (first, size) = (self.first(), self.size());
        [
            self.slot(),
            self.attributes(),
            first,
            size,
            made,
            written,
            read >> 16,
        ]
    }
    fn long(&self) -> impl Iterator<Item = u16> {
        self.long()
    }
    fn short(&self) -> impl Iterator<Item = u16> {
        self.short()
    }
    fn is(&mut self, name: &[u16]) -> bool {
        self.is(name)
    }
}

/// A name that is looked for.
#[derive(Clone, Copy)]
struct Name {
    units: [u16; LONGEST],
    length: usize,
}

/// Whether a name is the next one of the vectors. Reads that one to its end.
fn agrees(mut name: impl Iterator<Item = u16>, vectors: &mut Numbers) -> Result<bool, Failure> {
    let mut same = true;
    for _ in 0..vectors.next::<usize>()? {
        same &= name.next() == Some(vectors.next()?);
    }
    Ok(same && name.next().is_none())
}

/// The first directory of the vectors.
#[cfg(target_os = "none")]
pub(crate) fn first() -> Result<Block<BYTES>, Failure> {
    Block::read(&mut Numbers::of(VECTORS))
}

/// Reads one directory. Returns how many entries agreed, or `None` if one did not.
fn directory<R: Reads>(
    bytes: &[u8],
    names: &[Name],
    vectors: &mut Numbers,
) -> Result<Option<usize>, Failure> {
    let size: usize = vectors.next()?;
    let bytes = bytes.get(..size).ok_or(Failure::Malformed)?;
    let wide = vectors.next::<u64>()? != 0;
    let wanted = if vectors.next::<u64>()? == 0 {
        Wanted::Files
    } else {
        Wanted::Label
    };
    let mut slot = vectors.next()?;
    let mut reader = R::new();
    let mut agreed: usize = 0;
    loop {
        let found = reader.next(bytes, wide, wanted, slot);
        if vectors.next::<u64>()? == 0 {
            return Ok((!found).then_some(agreed.saturating_add(1)));
        }
        let mut same = found;
        for number in reader.numbers() {
            same &= number == vectors.next()?;
        }
        same &= agrees(reader.long(), vectors)?;
        same &= agrees(reader.short(), vectors)?;
        let mut mine = 0_u32;
        for _ in 0..vectors.next::<usize>()? {
            mine |= 1_u32.wrapping_shl(vectors.next()?);
        }
        for (i, name) in (0..).zip(names) {
            let units = name.units.get(..name.length).ok_or(Failure::Malformed)?;
            same &= reader.is(units) == (mine.wrapping_shr(i) & 1 == 1);
        }
        if !same {
            return Ok(None);
        }
        let [at, ..] = reader.numbers();
        slot = at.saturating_add(1);
        agreed = agreed.saturating_add(1);
    }
}

/// Compares a reader's answers with the specification's. Returns how many agreed.
#[inline(never)]
pub(crate) fn replay<R: Reads>() -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let v = &mut vectors;
    let mut directories = [Block::<BYTES>::read(v)?, Block::read(v)?];
    let mut names = [Name {
        units: [0; LONGEST],
        length: 0,
    }; NAMES];
    if v.next::<usize>()? != NAMES {
        return Err(Failure::Malformed);
    }
    for name in &mut names {
        name.length = v.next()?;
        for unit in name
            .units
            .get_mut(..name.length)
            .ok_or(Failure::Malformed)?
        {
            *unit = v.next()?;
        }
    }
    let mut agreed: usize = 0;
    for _ in 0..v.next::<usize>()? {
        let which: usize = v.next()?;
        let block = directories.get_mut(which).ok_or(Failure::Malformed)?;
        let entries = block.changed(v, |bytes, v| directory::<R>(bytes, &names, v))?;
        agreed = agreed.saturating_add(entries.ok_or(Failure::Differs(agreed))?);
    }
    if agreed < FEWEST || vectors.any_left() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}
