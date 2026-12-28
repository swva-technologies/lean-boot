// SPDX-License-Identifier: MIT
//! Replays the vectors that `SavedVectors.lean` prints: the starts of disks, numbers of copies, and
//! the lives of disks with variables. A life has starts of the firmware, writes, saves that may be
//! cut off, and words that change on the disk.

use lean_boot_saved::{Kind, Place, most};
use lean_boot_variables::{Store, WORDS};

use crate::replay::{Failure, Numbers};
use crate::variables::{Key, look, mix, pattern};

/// The vectors, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/saved.vectors"));
/// The fewest answers that must be compared.
const FEWEST: usize = 3000;
/// Words of a store before its variables.
const OWN: usize = 32;
/// The most words of a copy.
const COPY: usize = most(WORDS);
/// The most bytes of the start of a disk.
const START: usize = 64;

/// What a disk has in its two places.
pub(crate) type Disk = [[u64; COPY]; 2];

/// The words for a replay: those of the disk, of the store and of a buffer.
pub(crate) struct Space {
    disk: Disk,
    store: [u64; WORDS],
    buffer: [u64; WORDS],
}

impl Space {
    /// Words that hold anything.
    pub(crate) const fn new() -> Self {
        const ANY: u64 = 0x5a5a_5a5a_5a5a_5a5a;
        Self {
            disk: [[ANY; COPY]; 2],
            store: [ANY; WORDS],
            buffer: [ANY; WORDS],
        }
    }
}

/// What keeps variables on a disk, to replay.
pub(crate) trait Keeps {
    /// What the start of a disk says.
    fn kind(start: &[u8]) -> Kind;
    /// Whether the copy with the first number is the newer one.
    fn newer(first: u64, second: u64) -> bool;
    /// Fills a store from a disk.
    fn load<const W: usize>(
        disk: &Disk,
        buffer: &mut [u64; W],
        store: &mut Store<W>,
        all: bool,
    ) -> Place;
    /// Makes the copy that goes to a place.
    fn save<'b, const W: usize>(
        place: Place,
        store: &mut Store<W>,
        buffer: &'b mut [u64; W],
        all: bool,
    ) -> (&'b [u64], Place);
}

/// The numbers of the copies on a disk.
pub(crate) fn numbers([first, second]: &Disk) -> [u64; 2] {
    let ([_, a, ..], [_, b, ..]) = (first, second);
    [*a, *b]
}

/// Reads one of the copies.
pub(crate) fn read([first, other]: &Disk, second: bool, to: &mut [u64]) {
    let copy = if second { other } else { first };
    for (to, from) in to.iter_mut().zip(copy) {
        *to = *from;
    }
}

/// The linked calls.
pub(crate) struct Linked;

impl Keeps for Linked {
    fn kind(start: &[u8]) -> Kind {
        lean_boot_saved::kind(start)
    }
    fn newer(first: u64, second: u64) -> bool {
        lean_boot_saved::newer(first, second)
    }
    fn load<const W: usize>(
        disk: &Disk,
        buffer: &mut [u64; W],
        store: &mut Store<W>,
        all: bool,
    ) -> Place {
        let get = |second, to: &mut [u64]| {
            read(disk, second, to);
            Ok::<(), core::convert::Infallible>(())
        };
        match lean_boot_saved::load(numbers(disk), get, buffer, store, all) {
            Ok(place) => place,
            Err(never) => match never {},
        }
    }
    fn save<'b, const W: usize>(
        place: Place,
        store: &mut Store<W>,
        buffer: &'b mut [u64; W],
        all: bool,
    ) -> (&'b [u64], Place) {
        lean_boot_saved::save(place, store, buffer, all)
    }
}

/// Compares answers with the specification's. Returns how many agreed.
#[inline(never)]
pub(crate) fn replay<K: Keeps>(space: &mut Space) -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let mut agreed: usize = 0;
    loop {
        let v = &mut vectors;
        let same = match v.next::<u64>()? {
            0 => break,
            1 => {
                let mut start = [0; START];
                let start = start.get_mut(..v.next()?).ok_or(Failure::Malformed)?;
                for byte in &mut *start {
                    *byte = v.next()?;
                }
                let answer = match K::kind(start) {
                    Kind::Foreign => 0,
                    Kind::Ours => 1,
                    Kind::Blank => 2,
                };
                v.next::<u64>()? == answer
            }
            2 => {
                let answer = K::newer(v.next()?, v.next()?);
                v.next::<u64>()? == answer.into()
            }
            3 => {
                match v.next::<usize>()? {
                    24 => live::<K, { OWN + 24 }>(v, &mut agreed, space)?,
                    90 => live::<K, { OWN + 90 }>(v, &mut agreed, space)?,
                    400 => live::<K, { OWN + 400 }>(v, &mut agreed, space)?,
                    12_288 => live::<K, WORDS>(v, &mut agreed, space)?,
                    _ => return Err(Failure::Malformed),
                }
                continue;
            }
            _ => return Err(Failure::Malformed),
        };
        if !same {
            return Err(Failure::Differs(agreed));
        }
        agreed = agreed.saturating_add(1);
    }
    if agreed < FEWEST || vectors.any_left() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}

/// Replays one life of a disk, for a store of `W` words.
fn live<K: Keeps, const W: usize>(
    vectors: &mut Numbers,
    agreed: &mut usize,
    space: &mut Space,
) -> Result<(), Failure> {
    let all = vectors.next::<u64>()? == 1;
    let Space {
        disk,
        store,
        buffer,
    } = space;
    let store = Store::within(store.first_chunk_mut::<W>().ok_or(Failure::Malformed)?);
    let buffer = buffer.first_chunk_mut::<W>().ok_or(Failure::Malformed)?;
    store.start();
    *disk = [[0; COPY]; 2];
    let mut place = Place {
        second: false,
        number: 0,
    };
    loop {
        let v = &mut *vectors;
        let same = match v.next::<u64>()? {
            10 => {
                place = K::load(disk, buffer, store, all);
                let right = [place.second.into(), place.number] == [v.next()?, v.next()?];
                right & (look(&mut &mut *store) == [v.next()?, v.next()?, v.next()?])
            }
            11 => {
                let key = Key::read(v)?;
                let (attributes, more) = (v.next()?, v.next::<u64>()? == 1);
                let (length, first) = (v.next::<usize>()?, v.next()?);
                let bytes = pattern(first);
                let data = bytes.get(..length).ok_or(Failure::Malformed)?;
                // Whether it was written shows when the store is saved.
                let _ = store.set(key.vendor, key.name(), attributes, data, more);
                continue;
            }
            12 => {
                let (words, after) = K::save(place, store, buffer, all);
                let to = place.second;
                place = after;
                let sum = words.iter().fold(0, |sum, word| mix(sum, *word));
                let mine = [
                    to.into(),
                    words.len() as u64,
                    sum,
                    after.second.into(),
                    after.number,
                ];
                let mut same = true;
                for number in mine {
                    same &= v.next::<u64>()? == number;
                }
                // The save may be cut off.
                for (to, from) in half(disk, to).iter_mut().zip(words).take(v.next()?) {
                    *to = *from;
                }
                same
            }
            13 => {
                let to = half(disk, v.next::<u64>()? == 1);
                let word = to.get_mut(v.next::<usize>()?).ok_or(Failure::Malformed)?;
                *word = v.next()?;
                continue;
            }
            14 => return Ok(()),
            15 => {
                store.close();
                continue;
            }
            _ => return Err(Failure::Malformed),
        };
        if !same {
            return Err(Failure::Differs(*agreed));
        }
        *agreed = agreed.saturating_add(1);
    }
}

/// One of the two places.
const fn half([first, other]: &mut Disk, second: bool) -> &mut [u64; COPY] {
    if second { other } else { first }
}

/// A disk and a store to measure on: the store holds so many variables of so many bytes.
#[cfg(target_os = "none")]
pub(crate) fn prepare(space: &mut Space, count: u8, bytes: usize) -> Option<()> {
    let store = Store::within(&mut space.store);
    store.start();
    let data = pattern(3);
    for i in 0..count {
        let name = [b'V', 0, i, 1];
        let vendor = lean_boot_variables::Vendor(1, 2);
        store
            .set(vendor, &name, 7, data.get(..bytes)?, false)
            .ok()?;
    }
    space.disk = [[0; COPY]; 2];
    Some(())
}

/// Saves the store and loads it again. `time` counts each of the two.
#[cfg(target_os = "none")]
pub(crate) fn round<K: Keeps>(
    space: &mut Space,
    mut time: impl FnMut(usize, &mut dyn FnMut()),
) -> Option<()> {
    let Space {
        disk,
        store,
        buffer,
    } = space;
    let store = Store::within(store);
    let before = look(&mut &mut *store);
    let place = Place {
        second: false,
        number: 1,
    };
    let mut saved = None;
    time(0, &mut || {
        let (words, after) = K::save(place, store, buffer, false);
        saved = Some((words.len(), after));
    });
    let (length, after) = saved?;
    let words = buffer.get(OWN.checked_sub(3)?..)?.get(..length)?;
    for (to, from) in half(disk, false).iter_mut().zip(words) {
        *to = *from;
    }
    let mut loaded = None;
    time(1, &mut || {
        loaded = Some(K::load(disk, buffer, store, false));
    });
    (loaded == Some(after) && look(&mut &mut *store) == before).then_some(())
}
