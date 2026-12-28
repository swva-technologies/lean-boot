// SPDX-License-Identifier: MIT
//! The store of variables written directly in Rust. It exists only to be compared with the
//! proved one, in answers and in instructions; nothing else may use it.

use lean_boot_variables::{Refusal, Vendor};

use crate::variables::{Calls, Found, Stores, Value};

/// Bytes of a record before its name: the vendor, the attributes and the two lengths.
const HEAD: usize = 40;

/// The attributes of a variable that lasts and can be seen at run time.
const LASTING: u64 = 7;

/// The store: records one after the other, each filled up to a multiple of eight bytes.
pub(crate) struct Records<'s> {
    words: &'s mut [u64],
    used: usize,
    ended: bool,
}

/// One record.
struct Record<'s> {
    words: &'s [u64],
}

impl Record<'_> {
    fn number(&self, i: usize) -> u64 {
        self.words.get(i).copied().unwrap_or(0)
    }

    fn length(&self, i: usize) -> usize {
        usize::try_from(self.number(i)).unwrap_or(0)
    }

    /// How many words it takes.
    fn size(&self) -> usize {
        size(self.length(3), self.length(4))
    }

    fn part(&self, at: usize, length: usize) -> impl Iterator<Item = u8> {
        let words = self.words.get(at..).unwrap_or_default();
        words.iter().flat_map(|w| w.to_le_bytes()).take(length)
    }

    fn is(&self, vendor: Vendor, name: &[u8]) -> bool {
        Vendor(self.number(0), self.number(1)) == vendor
            && self.length(3) == name.len()
            && self.name().eq(name.iter().copied())
    }
}

impl Found for Record<'_> {
    fn head(&self) -> [u64; 3] {
        [self.number(0), self.number(1), self.number(2)]
    }
    fn name(&self) -> impl Iterator<Item = u8> {
        self.part(HEAD / 8, self.length(3))
    }
    fn data(&self) -> impl Iterator<Item = u8> {
        let name = self.length(3);
        self.part((HEAD / 8).saturating_add(name.div_ceil(8)), self.length(4))
    }
}

/// How many words a record with these lengths takes.
const fn size(name: usize, data: usize) -> usize {
    (HEAD / 8)
        .saturating_add(name.div_ceil(8))
        .saturating_add(data.div_ceil(8))
}

/// Writes bytes into words from a byte on, and zeros up to the end of the last word.
fn put(words: &mut [u64], at: usize, bytes: &[u8]) {
    let first = at % 8;
    let mut bytes = bytes.iter();
    for (i, word) in words.iter_mut().skip(at / 8).enumerate() {
        if bytes.len() == 0 {
            return;
        }
        let from = if i == 0 { first } else { 0 };
        let mut all = if from == 0 {
            [0; 8]
        } else {
            word.to_le_bytes()
        };
        for (to, byte) in all.iter_mut().skip(from).zip(bytes.by_ref()) {
            *to = *byte;
        }
        *word = u64::from_le_bytes(all);
    }
}

impl Records<'_> {
    fn at(&self, at: usize) -> Option<Record<'_>> {
        let words = self.words.get(at..self.used)?;
        (!words.is_empty()).then_some(Record { words })
    }

    fn sees(&self, record: &Record<'_>) -> bool {
        !self.ended || record.number(2) & 4 != 0
    }

    /// The place of the variable with a name.
    fn place(&self, vendor: Vendor, name: &[u8]) -> Option<usize> {
        let mut at: usize = 0;
        while let Some(record) = self.at(at) {
            if record.is(vendor, name) && self.sees(&record) {
                return Some(at);
            }
            at = at.saturating_add(record.size());
        }
        None
    }

    /// Takes a record away.
    fn remove(&mut self, at: usize, size: usize) {
        self.words
            .copy_within(at.saturating_add(size)..self.used, at);
        self.used = self.used.saturating_sub(size);
    }
}

impl Calls for Records<'_> {
    fn set(&mut self, vendor: Vendor, name: &[u8], value: Value<'_>) -> Result<(), Refusal> {
        let Value {
            attributes,
            data,
            more,
        } = value;
        // Boot services may have ended, and then a variable that is hidden is there all the same.
        let ended = core::mem::replace(&mut self.ended, false);
        let old = self.place(vendor, name);
        self.ended = ended;
        let removes = !more && (data.is_empty() || attributes & 6 == 0);
        let lasts = |at| self.at(at).is_none_or(|r| r.number(2) == LASTING);
        if ended && !(old.is_none_or(lasts) && (removes || attributes == LASTING)) {
            return Err(Refusal::Ended);
        }
        let record = old.and_then(|at| self.at(at));
        let (old_size, old_length) = record.as_ref().map_or((0, 0), |r| (r.size(), r.length(4)));
        if removes {
            let at = old.ok_or(Refusal::Missing)?;
            self.remove(at, old_size);
            return Ok(());
        }
        if data.is_empty() {
            return Ok(());
        }
        if record.is_some_and(|r| r.number(2) != attributes) {
            return Err(Refusal::Different);
        }
        let kept = if more { old_length } else { 0 };
        let length = kept.saturating_add(data.len());
        let new = size(name.len(), length);
        let largest = self.words.len() / 3;
        let others = self.used.saturating_sub(old_size);
        let capacity = self.words.len().saturating_sub(largest);
        if new > largest || others.saturating_add(new) > capacity {
            return Err(Refusal::Full);
        }
        // The old one goes to the end, and is written over there.
        if let Some(at) = old {
            self.words
                .get_mut(at..self.used)
                .unwrap_or_default()
                .rotate_left(old_size);
        }
        self.used = others.saturating_add(new);
        let words = self.words.get_mut(others..self.used).unwrap_or_default();
        let head = [
            vendor.0,
            vendor.1,
            attributes,
            name.len() as u64,
            length as u64,
        ];
        for (to, from) in words.iter_mut().zip(head) {
            *to = from;
        }
        put(words, HEAD, name);
        let start = HEAD.saturating_add(name.len().next_multiple_of(8));
        put(words, start.saturating_add(kept), data);
        Ok(())
    }

    fn find(&mut self, vendor: Vendor, name: &[u8]) -> Option<impl Found> {
        self.at(self.place(vendor, name)?)
    }

    fn next(&mut self, vendor: Vendor, name: &[u8]) -> Option<Option<impl Found>> {
        let mut at = 0;
        if !name.is_empty() {
            at = self.place(vendor, name)?;
            at = at.saturating_add(self.at(at)?.size());
        }
        while let Some(record) = self.at(at) {
            if self.sees(&record) {
                return Some(self.at(at));
            }
            at = at.saturating_add(record.size());
        }
        Some(None)
    }

    fn close(&mut self) {
        self.ended = true;
    }

    fn used(&self) -> u64 {
        (self.used as u64).saturating_mul(8)
    }
}

/// The store written in Rust.
pub(crate) struct Written;

impl Stores for Written {
    type Store<'s, const W: usize> = Records<'s>;
    fn start<const W: usize>(words: &mut [u64; W]) -> Records<'_> {
        Records {
            words: words.get_mut(32..).unwrap_or_default(),
            used: 0,
            ended: false,
        }
    }
}
