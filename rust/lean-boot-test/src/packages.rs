// SPDX-License-Identifier: MIT
//! Replays the vectors that `PackageVectors.lean` prints: lists of packages for the HII database
//! and packages by themselves, whole and damaged, with the specification's answers.

use lean_boot_packages::{self as packages, Guid, Holds, LANGUAGES};

use crate::replay::{Failure, Numbers};

/// The vectors, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/packages.vectors"));
/// The fewest answers that must be compared.
const FEWEST: usize = 15_000;
/// The most bytes of a list or a package.
const BYTES: usize = 1024;
/// The most numbers of an answer. Those that an answer does not have are 0.
pub(crate) const ANSWER: usize = 10;

/// What is asked about some bytes.
#[derive(Clone, Copy)]
pub(crate) enum Question {
    /// Whether a list is good.
    Good,
    /// The package at a place, if it is not the end.
    Package(usize),
    /// Whether there is a package of a type from a place on.
    Typed(u8, Option<Guid>, usize),
    /// What a package of strings has as a whole.
    Strings,
    /// The block of a number.
    Named(u16),
    /// The string of a number.
    String(u16),
    /// A font of a package of strings.
    Font(usize),
    /// Where the name of a font that is a package ends.
    Face,
    /// A keyboard layout.
    Layout(usize),
}

/// A reader to replay.
pub(crate) trait Answers {
    /// The numbers of an answer, if there is one.
    fn answer(question: Question, bytes: &[u8]) -> Option<[u64; ANSWER]>;
}

/// An answer that has these numbers.
pub(crate) fn joined(first: &[u64], rest: &[u64]) -> [u64; ANSWER] {
    let mut answer = [0; ANSWER];
    for (to, from) in answer.iter_mut().zip(first.iter().chain(rest)) {
        *to = *from;
    }
    answer
}

/// The linked one.
pub(crate) struct Linked;

impl Answers for Linked {
    fn answer(question: Question, bytes: &[u8]) -> Option<[u64; ANSWER]> {
        let after = |start: usize, part: &[u8]| Some(start.checked_add(part.len())? as u64);
        Some(match question {
            Question::Good => packages::is_good(bytes).then_some([0; _])?,
            Question::Package(place) => {
                let found = packages::next(bytes, place)?;
                joined(&[found.kind.into(), found.range.end as u64], &[])
            }
            Question::Typed(kind, guid, place) => {
                packages::has_type(bytes, place, kind, guid).then_some([0; _])?
            }
            Question::Strings => {
                let all = packages::strings(bytes)?;
                joined(
                    &[
                        after(LANGUAGES, all.languages)?,
                        after(LANGUAGES, all.language)?,
                    ],
                    &[all.last.into(), all.end as u64, all.font.into()],
                )
            }
            Question::Named(number) => {
                let found = packages::named(bytes, number)?;
                let block = (found.block.start as u64, found.block.end as u64);
                let head = [block.0, found.before.into(), found.after.into(), block.1];
                match found.holds {
                    Holds::Text {
                        wide,
                        font,
                        start,
                        text,
                    } => {
                        let wide = if wide { 2 } else { 1 };
                        let text = (text.start as u64, text.end as u64);
                        let rest = [1, wide, font.into(), start as u64, text.0, text.1];
                        joined(&head, &rest)
                    }
                    Holds::Same(other) => joined(&head, &[2, other.into()]),
                    Holds::Nothing => joined(&head, &[3]),
                }
            }
            Question::String(number) => {
                let found = packages::string(bytes, number)?;
                let wide = if found.wide { 2 } else { 1 };
                let range = [found.range.start as u64, found.range.end as u64];
                joined(&[wide, found.font.into()], &range)
            }
            Question::Font(i) => {
                let found = packages::fonts(bytes).nth(i)?;
                let name = [found.name.start as u64, found.name.end as u64];
                joined(&[found.number.into()], &name)
            }
            Question::Face => joined(&[packages::font(bytes)?.name.end as u64], &[]),
            Question::Layout(i) => {
                let (range, _) = packages::layouts(bytes).nth(i)?;
                joined(&[range.start as u64, range.end as u64], &[])
            }
        })
    }
}

/// The next question of the vectors, or nothing after the last one about the same bytes.
fn question(v: &mut Numbers) -> Result<Option<Question>, Failure> {
    let sort: u64 = v.next()?;
    if sort == 0 {
        return Ok(None);
    }
    let mut rest = [0; 4];
    for number in &mut rest {
        *number = v.next::<u64>()?;
    }
    let [a, low, high, place] = rest;
    let size = |number: u64| usize::try_from(number).map_err(|_| Failure::Malformed);
    let short = |number: u64| u16::try_from(number).map_err(|_| Failure::Malformed);
    Ok(Some(match sort {
        1 => Question::Good,
        2 => Question::Package(size(a)?),
        3 => {
            let kind = u8::try_from(a).map_err(|_| Failure::Malformed)?;
            let guid = (u128::from(high) << 64 | u128::from(low)).to_le_bytes();
            Question::Typed(kind, (kind == 1).then_some(guid), size(place)?)
        }
        4 => Question::Strings,
        5 => Question::Named(short(a)?),
        6 => Question::String(short(a)?),
        7 => Question::Font(size(a)?),
        8 => Question::Face,
        9 => Question::Layout(size(a)?),
        _ => return Err(Failure::Malformed),
    }))
}

/// The next bytes of the vectors, and how many there are.
fn load(v: &mut Numbers, bytes: &mut [u8; BYTES]) -> Result<usize, Failure> {
    let length: usize = v.next()?;
    for byte in bytes.get_mut(..length).ok_or(Failure::Malformed)? {
        *byte = v.next()?;
    }
    Ok(length)
}

/// Compares the answers with the specification's. Returns how many agreed.
#[inline(never)]
pub(crate) fn replay<A: Answers>() -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let v = &mut vectors;
    let mut bytes = [0; BYTES];
    let mut agreed: usize = 0;
    while v.next::<u64>()? == 1 {
        let length = load(v, &mut bytes)?;
        let bytes = bytes.get(..length).ok_or(Failure::Malformed)?;
        while let Some(question) = question(v)? {
            let mut expected = None;
            if v.next::<u64>()? == 1 {
                let mut numbers = [0; ANSWER];
                for number in &mut numbers {
                    *number = v.next()?;
                }
                expected = Some(numbers);
            }
            if A::answer(question, bytes) != expected {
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
