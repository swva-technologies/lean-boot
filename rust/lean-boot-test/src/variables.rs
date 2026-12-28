// SPDX-License-Identifier: MIT
//! Replays the vectors that `VariableVectors.lean` prints: the lives of stores of variables,
//! with the specification's answer to each call and what the store shows after it.

use lean_boot_variables::{Refusal, Store, Variable, Vendor, WORDS};

use crate::replay::{Failure, Numbers};

/// The vectors, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/variables.vectors"));
/// The fewest answers that must be compared.
const FEWEST: usize = 9000;
/// Words of a store before its variables.
const OWN: usize = 32;
/// The words that the firmware has for variables.
const ROOM: usize = WORDS - OWN;
/// The most bytes that are written.
const BYTES: usize = 40_000;
/// The most bytes of a name.
pub(crate) const LONGEST: usize = 24;

/// Words that hold anything, for a store of either sort.
pub(crate) type Space = [u64; WORDS];

/// What the vectors look at in a variable that was found.
pub(crate) trait Found {
    /// Whose it is, and its attributes.
    fn head(&self) -> [u64; 3];
    /// Its name.
    fn name(&self) -> impl Iterator<Item = u8>;
    /// What it holds.
    fn data(&self) -> impl Iterator<Item = u8>;
}

impl Found for Variable<'_> {
    fn head(&self) -> [u64; 3] {
        let Vendor(a, b) = self.vendor();
        [a, b, self.attributes()]
    }
    fn name(&self) -> impl Iterator<Item = u8> {
        self.name().iter()
    }
    fn data(&self) -> impl Iterator<Item = u8> {
        self.data().iter()
    }
}

/// A name and whose it is.
#[derive(Clone, Copy)]
pub(crate) struct Key {
    /// Whose it is.
    pub(crate) vendor: Vendor,
    bytes: [u8; LONGEST],
    length: usize,
}

impl Key {
    /// The empty one.
    const NONE: Self = Self {
        vendor: Vendor(0, 0),
        bytes: [0; LONGEST],
        length: 0,
    };

    /// The next one of the vectors.
    pub(crate) fn read(vectors: &mut Numbers) -> Result<Self, Failure> {
        let mut key = Self::NONE;
        key.vendor = Vendor(vectors.next()?, vectors.next()?);
        key.length = vectors.next()?;
        for byte in key.bytes.get_mut(..key.length).ok_or(Failure::Malformed)? {
            *byte = vectors.next()?;
        }
        Ok(key)
    }

    /// That of a variable.
    fn of(found: &impl Found) -> Self {
        let mut key = Self::NONE;
        let [a, b, _] = found.head();
        key.vendor = Vendor(a, b);
        for (to, from) in key.bytes.iter_mut().zip(found.name()) {
            *to = from;
            key.length = key.length.saturating_add(1);
        }
        key
    }

    /// The bytes of the name.
    pub(crate) fn name(&self) -> &[u8] {
        self.bytes.get(..self.length).unwrap_or_default()
    }
}

/// What is written.
#[derive(Clone, Copy)]
pub(crate) struct Value<'v> {
    /// The attributes.
    pub(crate) attributes: u64,
    /// The bytes.
    pub(crate) data: &'v [u8],
    /// Whether they go after those that are there.
    pub(crate) more: bool,
}

/// A store to replay.
pub(crate) trait Calls {
    /// Writes a variable.
    fn set(&mut self, vendor: Vendor, name: &[u8], value: Value<'_>) -> Result<(), Refusal>;
    /// Finds one.
    fn find(&mut self, vendor: Vendor, name: &[u8]) -> Option<impl Found>;
    /// The one after one.
    fn next(&mut self, vendor: Vendor, name: &[u8]) -> Option<Option<impl Found>>;
    /// Boot services end.
    fn close(&mut self);
    /// How many bytes are used.
    fn used(&self) -> u64;
}

impl<const W: usize> Calls for &mut Store<W> {
    fn set(&mut self, vendor: Vendor, name: &[u8], value: Value<'_>) -> Result<(), Refusal> {
        Store::set(self, vendor, name, value.attributes, value.data, value.more)
    }
    fn find(&mut self, vendor: Vendor, name: &[u8]) -> Option<impl Found> {
        Store::find(self, vendor, name)
    }
    fn next(&mut self, vendor: Vendor, name: &[u8]) -> Option<Option<impl Found>> {
        Store::next(self, vendor, name)
    }
    fn close(&mut self) {
        Store::close(self);
    }
    fn used(&self) -> u64 {
        self.space().used
    }
}

/// How a store is started.
pub(crate) trait Stores {
    /// A store.
    type Store<'s, const W: usize>: Calls;
    /// Starts an empty one.
    fn start<const W: usize>(words: &mut [u64; W]) -> Self::Store<'_, W>;
}

/// The linked store.
pub(crate) struct Linked;

impl Stores for Linked {
    type Store<'s, const W: usize> = &'s mut Store<W>;
    fn start<const W: usize>(words: &mut [u64; W]) -> &mut Store<W> {
        let store = Store::within(words);
        store.start();
        store
    }
}

/// One more number in a checksum.
pub(crate) const fn mix(sum: u64, number: u64) -> u64 {
    (sum.rotate_left(5) ^ number).wrapping_mul(0x517c_c1b7_2722_0a95)
}

/// A checksum of a variable.
fn sum_of(sum: u64, found: &impl Found) -> u64 {
    let lengths = [found.name().count() as u64, found.data().count() as u64];
    let sum = found.head().into_iter().chain(lengths).fold(sum, mix);
    let bytes = found.name().chain(found.data());
    bytes.fold(sum, |sum, byte| mix(sum, byte.into()))
}

/// How many words the variables take, how many can be seen, and a checksum of those.
pub(crate) fn look(store: &mut impl Calls) -> [u64; 3] {
    let (mut count, mut sum): (u64, u64) = (0, 0);
    let mut key = Key::NONE;
    loop {
        let last = key;
        let Some(Some(found)) = store.next(last.vendor, last.name()) else {
            break;
        };
        count = count.saturating_add(1);
        sum = sum_of(sum, &found);
        key = Key::of(&found);
    }
    [store.used() / 8, count, sum]
}

/// The number of a refusal.
const fn status(refusal: Refusal) -> u64 {
    match refusal {
        Refusal::Missing => 1,
        Refusal::Different => 2,
        Refusal::Full => 3,
        Refusal::Ended => 4,
    }
}

/// Compares a store's answers with the specification's. Returns how many agreed.
#[inline(never)]
pub(crate) fn replay<S: Stores>(space: &mut Space) -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let mut agreed = 0;
    loop {
        match vectors.next::<u64>()? {
            0 => {}
            6 => break,
            _ => return Err(Failure::Malformed),
        }
        let v = &mut vectors;
        match v.next::<usize>()? {
            0 => live::<S, OWN>(v, &mut agreed, space)?,
            24 => live::<S, { OWN + 24 }>(v, &mut agreed, space)?,
            90 => live::<S, { OWN + 90 }>(v, &mut agreed, space)?,
            400 => live::<S, { OWN + 400 }>(v, &mut agreed, space)?,
            ROOM => live::<S, WORDS>(v, &mut agreed, space)?,
            _ => return Err(Failure::Malformed),
        }
    }
    if agreed < FEWEST || vectors.any_left() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}

/// Replays one life of a store of `W` words.
fn live<S: Stores, const W: usize>(
    vectors: &mut Numbers,
    agreed: &mut usize,
    space: &mut Space,
) -> Result<(), Failure> {
    let mut store = S::start::<W>(space.first_chunk_mut().ok_or(Failure::Malformed)?);
    loop {
        let same = match vectors.next::<u64>()? {
            1 => write(vectors, &mut store)?,
            2 => {
                let key = Key::read(vectors)?;
                let found = store.find(key.vendor, key.name());
                let answer = found.map_or([1, 0], |found| [0, sum_of(0, &found)]);
                answer == [vectors.next()?, vectors.next()?]
            }
            3 => {
                let key = Key::read(vectors)?;
                let answer = match store.next(key.vendor, key.name()) {
                    None => [1, 0],
                    Some(None) => [2, 0],
                    Some(Some(found)) => [0, sum_of(0, &found)],
                };
                answer == [vectors.next()?, vectors.next()?]
            }
            4 => {
                store.close();
                look(&mut store) == [vectors.next()?, vectors.next()?, vectors.next()?]
            }
            5 => return Ok(()),
            _ => return Err(Failure::Malformed),
        };
        if !same {
            return Err(Failure::Differs(*agreed));
        }
        *agreed = agreed.saturating_add(1);
    }
}

/// The bytes that are written, from a first one on.
pub(crate) fn pattern(first: u8) -> [u8; BYTES] {
    let mut bytes = [0; BYTES];
    let mut byte = first;
    for to in &mut bytes {
        *to = byte;
        byte = byte.wrapping_add(7);
    }
    bytes
}

/// Makes one write, and says whether all is as the vectors have it.
fn write(vectors: &mut Numbers, store: &mut impl Calls) -> Result<bool, Failure> {
    let key = Key::read(vectors)?;
    let attributes = vectors.next()?;
    let more = vectors.next::<u64>()? == 1;
    let length: usize = vectors.next()?;
    let first: u8 = vectors.next()?;
    let bytes = pattern(first);
    let value = Value {
        attributes,
        data: bytes.get(..length).ok_or(Failure::Malformed)?,
        more,
    };
    let answer = store
        .set(key.vendor, key.name(), value)
        .map_or_else(status, |()| 0);
    let expected = [vectors.next()?, vectors.next()?, vectors.next()?];
    let sum = vectors.next()?;
    let [used, count, mine] = look(store);
    Ok([answer, used, count] == expected && mine == sum)
}
