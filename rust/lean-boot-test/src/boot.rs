// SPDX-License-Identifier: MIT
//! Replays the vectors that `BootVectors.lean` prints: what to try in turn, what load options
//! say, and dates, with the specification's answers.

use lean_boot_clock::Date;
use lean_boot_option::{LoadOption, Refusal};
use lean_boot_order::Attempt;

use crate::replay::{Failure, Numbers};

/// The vectors, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/boot.vectors"));
/// The fewest answers that must be compared.
const FEWEST: usize = 4000;
/// The most bytes of an option or a variable.
const BYTES: usize = 512;

/// The cores to replay.
pub(crate) trait Answers {
    /// What to try after so many things failed.
    fn attempt(next: &[u8], order: &[u8], disks: u64, failed: u64) -> Option<Attempt>;
    /// Reads a load option.
    fn read(option: &[u8]) -> Result<LoadOption<'_>, Refusal>;
    /// The date of a moment.
    fn date(seconds: u32) -> Date;
    /// The moment of a date.
    fn seconds(date: &Date) -> Option<u32>;
}

/// The linked ones.
pub(crate) struct Linked;

impl Answers for Linked {
    fn attempt(next: &[u8], order: &[u8], disks: u64, failed: u64) -> Option<Attempt> {
        lean_boot_order::attempt(next, order, disks, failed)
    }
    fn read(option: &[u8]) -> Result<LoadOption<'_>, Refusal> {
        lean_boot_option::read(option)
    }
    fn date(seconds: u32) -> Date {
        lean_boot_clock::date(seconds)
    }
    fn seconds(date: &Date) -> Option<u32> {
        lean_boot_clock::seconds(date)
    }
}

/// Some bytes of the vectors.
struct Read {
    bytes: [u8; BYTES],
    length: usize,
}

impl Read {
    fn next(vectors: &mut Numbers) -> Result<Self, Failure> {
        let mut bytes = [0; BYTES];
        let length: usize = vectors.next()?;
        for byte in bytes.get_mut(..length).ok_or(Failure::Malformed)? {
            *byte = vectors.next()?;
        }
        Ok(Self { bytes, length })
    }

    fn get(&self) -> &[u8] {
        self.bytes.get(..self.length).unwrap_or_default()
    }
}

/// Everything there is to try.
fn order<A: Answers>(vectors: &mut Numbers) -> Result<bool, Failure> {
    let (next, order) = (Read::next(vectors)?, Read::next(vectors)?);
    let disks = vectors.next()?;
    let mut same = true;
    for _ in 0..vectors.next::<usize>()? {
        let failed = vectors.next()?;
        let answer = match A::attempt(next.get(), order.get(), disks, failed) {
            None => [0, 0],
            Some(Attempt::Option(number)) => [1, number.into()],
            Some(Attempt::Fallback(disk)) => [2, disk],
        };
        same &= answer == [vectors.next()?, vectors.next()?];
    }
    Ok(same)
}

/// One load option.
fn option<A: Answers>(vectors: &mut Numbers) -> Result<bool, Failure> {
    let bytes = Read::next(vectors)?;
    let mut numbers: [usize; 5] = [0; 5];
    for number in &mut numbers {
        *number = vectors.next()?;
    }
    let [status, path, path_length, data, data_length] = numbers;
    let part = |start: usize, length: usize| {
        let part = bytes.get().get(start..start.saturating_add(length));
        part.ok_or(Failure::Malformed)
    };
    let expected = match status {
        0 => Ok(LoadOption {
            path: part(path, path_length)?,
            data: part(data, data_length)?,
        }),
        1 => Err(Refusal::Damaged),
        2 => Err(Refusal::Off),
        _ => return Err(Failure::Malformed),
    };
    Ok(A::read(bytes.get()) == expected)
}

/// The next date of the vectors.
fn date(vectors: &mut Numbers) -> Result<Date, Failure> {
    Ok(Date {
        year: vectors.next()?,
        month: vectors.next()?,
        day: vectors.next()?,
        hour: vectors.next()?,
        minute: vectors.next()?,
        second: vectors.next()?,
    })
}

/// Compares the answers with the specification's. Returns how many agreed.
#[inline(never)]
pub(crate) fn replay<A: Answers>() -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let v = &mut vectors;
    let mut agreed: usize = 0;
    loop {
        let same = match v.next::<u64>()? {
            1 => order::<A>(v)?,
            2 => option::<A>(v)?,
            3 => A::date(v.next()?) == date(v)?,
            4 => {
                let answer = A::seconds(&date(v)?);
                let missing = v.next::<u64>()? == 1;
                let expected = v.next()?;
                answer == (!missing).then_some(expected)
            }
            5 => break,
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
