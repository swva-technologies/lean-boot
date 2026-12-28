// SPDX-License-Identifier: MIT
//! Variables on a disk, written directly in Rust. It exists only to be compared with the proved
//! code, in answers and in instructions; nothing else may use it. The store that it fills and
//! empties is the linked one.

use lean_boot_saved::{Kind, MARK, Place};
use lean_boot_variables::{Store, Vendor};

use crate::saved::{Disk, Keeps, numbers, read};

/// Words of a variable before its name.
const HEAD: usize = 5;
/// Words before the variables: a checksum, the number and the size.
const FRONT: usize = 3;

/// The same, written in Rust.
pub(crate) struct Written;

/// One variable in some words.
struct Record<'w> {
    words: &'w [u64],
    name: usize,
    data: usize,
}

impl<'w> Record<'w> {
    /// The one at the start of some words, and the words after it.
    fn first(words: &'w [u64]) -> Option<(Self, &'w [u64])> {
        let [_, _, name, data, _, ..] = words else {
            return None;
        };
        let (name, data) = (usize::try_from(*name).ok()?, usize::try_from(*data).ok()?);
        let size = HEAD
            .checked_add(name.div_ceil(8))?
            .checked_add(data.div_ceil(8))?;
        let (words, rest) = words.split_at_checked(size)?;
        Some((Self { words, name, data }, rest))
    }

    fn bytes(&self, at: usize, length: usize) -> &'w [u8] {
        lean_boot_variables::Bytes::of(self.words.get(at..).unwrap_or_default(), length).as_slice()
    }

    fn name(&self) -> &'w [u8] {
        self.bytes(HEAD, self.name)
    }

    fn data(&self) -> &'w [u8] {
        self.bytes(HEAD.saturating_add(self.name.div_ceil(8)), self.data)
    }

    /// Whether the bytes that fill up the words of the name and of the data are zeros.
    fn tidy(&self) -> bool {
        let zeros = |at: usize, length: usize| {
            let rest = length % 8;
            let last = self.words.get(at.saturating_add(length / 8));
            rest == 0
                || last.is_none_or(|word| word.to_le_bytes().iter().skip(rest).all(|b| *b == 0))
        };
        zeros(HEAD, self.name) && zeros(HEAD.saturating_add(self.name.div_ceil(8)), self.data)
    }

    fn lasts(&self, all: bool) -> bool {
        let attributes = self.words.get(4).copied().unwrap_or(0);
        let name = self.name();
        (attributes == 7 || all && attributes == 3)
            && !name.is_empty()
            && name.len().is_multiple_of(2)
            && self.data > 0
            && name.chunks(2).all(|letter| letter != [0, 0])
    }
}

/// The checksum of some words, bit by bit as in the Lean code.
fn sum(words: &[u64]) -> u64 {
    let mut sum = u32::MAX;
    for byte in words.iter().flat_map(|word| word.to_le_bytes()) {
        sum ^= u32::from(byte);
        for _ in 0..8 {
            sum = (sum >> 1) ^ (0xedb8_8320 & (sum & 1).wrapping_neg());
        }
    }
    (!sum).into()
}

/// The number of a copy and the words of its variables, if it is good.
fn good(copy: &[u64], room: usize) -> Option<(u64, &[u64])> {
    let [first, number, used, ..] = copy else {
        return None;
    };
    let used = usize::try_from(*used).ok().filter(|used| *used <= room)?;
    let copy = copy.get(..FRONT.checked_add(used)?)?;
    if sum(copy.get(1..)?) != *first {
        return None;
    }
    let all = copy.get(FRONT..)?;
    let mut rest = all;
    while !rest.is_empty() {
        let (record, after) = Record::first(rest)?;
        if !record.tidy() {
            return None;
        }
        rest = after;
    }
    Some((*number, all))
}

/// Writes the variables in some words that last to a store.
fn carry<const W: usize>(mut words: &[u64], to: &mut Store<W>, all: bool) {
    while let Some((record, rest)) = Record::first(words) {
        if let ([a, b, _, _, attributes, ..], true) = (record.words, record.lasts(all)) {
            let _ = to.set(
                Vendor(*a, *b),
                record.name(),
                *attributes,
                record.data(),
                false,
            );
        }
        words = rest;
    }
}

impl Keeps for Written {
    fn kind(start: &[u8]) -> Kind {
        if start.starts_with(&MARK) {
            Kind::Ours
        } else if start.iter().all(|byte| *byte == 0) {
            Kind::Blank
        } else {
            Kind::Foreign
        }
    }

    fn newer(first: u64, second: u64) -> bool {
        first.wrapping_sub(second) < 1 << 63
    }

    fn load<const W: usize>(
        disk: &Disk,
        buffer: &mut [u64; W],
        store: &mut Store<W>,
        all: bool,
    ) -> Place {
        store.start();
        let [a, b] = numbers(disk);
        let first = Self::newer(a, b);
        for second in [!first, first] {
            buffer.fill(0);
            read(disk, second, buffer);
            if let Some((number, words)) = good(buffer, W.saturating_sub(32)) {
                carry(words, store, all);
                return Place {
                    second: !second,
                    number: number.wrapping_add(1),
                };
            }
        }
        Place {
            second: false,
            number: 1,
        }
    }

    fn save<'b, const W: usize>(
        place: Place,
        store: &mut Store<W>,
        buffer: &'b mut [u64; W],
        all: bool,
    ) -> (&'b [u64], Place) {
        let copy = Store::within(buffer);
        copy.start();
        let used = usize::try_from(store.space().used / 8).unwrap_or(0);
        let words = store.words().get(32..).unwrap_or_default();
        carry(words.get(..used).unwrap_or_default(), copy, all);
        let used = copy.space().used / 8;
        let words = buffer.get_mut(29..).unwrap_or_default();
        let length = FRONT.saturating_add(usize::try_from(used).unwrap_or(0));
        let words = words.get_mut(..length).unwrap_or_default();
        if let [_, number, size, ..] = words {
            (*number, *size) = (place.number, used);
        }
        let right = sum(words.get(1..).unwrap_or_default());
        if let [first, ..] = words {
            *first = right;
        }
        let after = Place {
            second: !place.second,
            number: place.number.wrapping_add(1),
        };
        (words, after)
    }
}
