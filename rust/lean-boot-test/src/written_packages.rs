// SPDX-License-Identifier: MIT
//! A reader of lists of packages written in Rust. It is here to compare its instruction count with
//! that of the linked one, and to have a second answer to every question.

use core::ops::Range;

use lean_boot_packages::{END, Guid, LANGUAGES, LIST, PACKAGE};

use crate::packages::{ANSWER, Answers, Question, joined};

/// The kinds that are read further.
mod kind {
    pub(super) const ALL: u8 = 0;
    pub(super) const GUID: u8 = 1;
    pub(super) const STRINGS: u8 = 4;
    pub(super) const KEYBOARD: u8 = 9;
}

/// The first bytes at a place.
fn bytes<const N: usize>(from: &[u8], at: usize) -> Option<[u8; N]> {
    from.get(at..)?.first_chunk().copied()
}

/// The number of 16 bits at a place.
fn half(from: &[u8], at: usize) -> Option<u16> {
    bytes(from, at).map(u16::from_le_bytes)
}

/// The number of 32 bits at a place.
fn word(from: &[u8], at: usize) -> Option<usize> {
    usize::try_from(u32::from_le_bytes(bytes(from, at)?)).ok()
}

/// Where the blocks of a package of strings start. A byte after the end counts as 0.
fn start(package: &[u8]) -> usize {
    let mut place = [0; 4];
    let given = package.get(8..).unwrap_or_default();
    place
        .iter_mut()
        .zip(given)
        .for_each(|(to, from)| *to = *from);
    usize::try_from(u32::from_le_bytes(place)).unwrap_or(usize::MAX)
}

/// A place that is some bytes after another.
fn after(at: usize, more: usize) -> Option<usize> {
    at.checked_add(more)
}

/// A package of a list.
struct Package {
    /// Its kind.
    kind: u8,
    /// Its bytes in the list, with its header.
    range: Range<usize>,
    /// The GUID that says what it is, if its kind is [`kind::GUID`].
    guid: Option<Guid>,
}

/// The package at a place in a list. The one at the end is a package too.
fn package(list: &[u8], at: usize) -> Option<Package> {
    let [a, b, c, kind] = bytes(list, at)?;
    let length = usize::try_from(u32::from_le_bytes([a, b, c, 0])).ok()?;
    let end = after(at, length).filter(|end| length >= PACKAGE && *end <= list.len())?;
    let guid = match kind {
        kind::GUID if length < 20 => return None,
        kind::GUID => Some(bytes(list, after(at, PACKAGE)?)?),
        _ => None,
    };
    Some(Package {
        kind,
        range: at..end,
        guid,
    })
}

/// The package at a place in a list, or nothing at the end of the list.
fn next(list: &[u8], at: usize) -> Option<Package> {
    package(list, at).filter(|found| found.kind != END)
}

/// The packages of a list, without the one at the end.
fn packages(list: &[u8]) -> impl Iterator<Item = Package> {
    let mut at = LIST;
    core::iter::from_fn(move || {
        let found = next(list, at)?;
        at = found.range.end;
        Some(found)
    })
}

/// Whether a list has a package of a type, from a place on. A GUID is a part of the type.
fn has_type(list: &[u8], from: usize, kind: u8, guid: Option<Guid>) -> bool {
    let mut at = from;
    while let Some(found) = next(list, at) {
        if (found.kind, found.guid) == (kind, guid) {
            return true;
        }
        at = found.range.end;
    }
    false
}

/// Whether a list makes sense: it states its length, its packages fill it, the last one ends it, and those that are
/// read here can be read.
fn is_good(list: &[u8]) -> bool {
    let mut end = LIST;
    let all = packages(list).all(|found| {
        end = found.range.end;
        let package = list.get(found.range).unwrap_or_default();
        match found.kind {
            kind::STRINGS => measure(package).is_some(),
            kind::KEYBOARD => {
                half(package, PACKAGE) == u16::try_from(layouts(package).count()).ok()
            }
            kind::ALL => false,
            _ => true,
        }
    });
    let last = package(list, end);
    all && word(list, 16) == Some(list.len())
        && last.is_some_and(|last| last.kind == END && last.range.end == list.len())
}

/// The keyboard layouts of a package.
fn layouts(package: &[u8]) -> impl Iterator<Item = Range<usize>> + '_ {
    let mut at: usize = 6;
    (0..half(package, PACKAGE).unwrap_or(0)).map_while(move |_| {
        let length = half(package, at).filter(|length| *length >= 23)?;
        let range = at..after(at, length.into()).filter(|end| *end <= package.len())?;
        at = range.end;
        Some(range)
    })
}

/// What a block of a package of strings holds. Its numbers stand for its strings.
enum Holds {
    /// Strings one after the other, from this place on, each with a 0 at its end.
    Texts {
        /// Whether a character takes two bytes, and not one.
        wide: bool,
        /// The number of their font, if they have one.
        font: Option<u8>,
        /// Where the first one starts.
        start: usize,
    },
    /// The same string as this number.
    Same(u16),
    /// Nothing: the numbers are left out.
    Gap,
    /// The font with this number. Its size, its style and its name start there. No string.
    Font(u8, usize),
    /// Something else that has no string.
    Other,
}

/// A block of a package of strings.
struct Block {
    /// Its bytes in the package.
    range: Range<usize>,
    /// Its first number.
    first: u32,
    /// How many numbers it has.
    count: u32,
    /// What it holds.
    holds: Holds,
}

/// The byte after a text and its 0.
fn text_end(from: &[u8], mut at: usize, wide: bool) -> Option<usize> {
    if wide {
        while half(from, at)? != 0 {
            at = after(at, 2)?;
        }
        after(at, 2)
    } else {
        let rest = from.get(at..)?;
        after(at, after(rest.iter().position(|byte| *byte == 0)?, 1)?)
    }
}

/// The block at a place, whose first number is `first`. `Some(None)` if the blocks end there.
fn block(package: &[u8], at: usize, first: u32) -> Option<Option<Block>> {
    let [sort] = bytes(package, at)?;
    let byte = |more| bytes::<1>(package, after(at, more)?).map(|[byte]| byte);
    let texts = |wide: bool| {
        // The lowest bit has a font follow, and the one above that a count.
        let (font, many) = (sort & 1 != 0, sort & 2 != 0);
        let mut start = after(at, 1)?;
        let mut number = None;
        if font {
            number = byte(1);
            start = after(start, 1)?;
        }
        let mut count = 1;
        if many {
            count = half(package, start)?.into();
            start = after(start, 2)?;
        }
        let holds = Holds::Texts {
            wide,
            font: number,
            start,
        };
        let end = (0..count).try_fold(start, |at, _| text_end(package, at, wide))?;
        Some((end, count, holds))
    };
    let extended = |head: usize, length: usize| {
        let holds = match byte(1)? {
            // The number, a size of 2 bytes, a style of 4 and a name.
            0x40 => {
                let info = after(at, after(head, 1)?)?;
                let end = text_end(package, after(info, 6)?, true)?;
                if end > after(at, length)? {
                    return None;
                }
                Holds::Font(byte(head)?, info)
            }
            _ => Holds::Other,
        };
        (length >= head).then_some((after(at, length)?, 0, holds))
    };
    let (end, count, holds) = match sort {
        0 => return Some(None),
        0x10..=0x13 => texts(false)?,
        0x14..=0x17 => texts(true)?,
        0x20 => (after(at, 3)?, 1, Holds::Same(half(package, after(at, 1)?)?)),
        0x21 => (
            after(at, 3)?,
            half(package, after(at, 1)?)?.into(),
            Holds::Gap,
        ),
        0x22 => (after(at, 2)?, byte(1)?.into(), Holds::Gap),
        0x30 => extended(3, byte(2)?.into())?,
        0x31 => extended(4, half(package, after(at, 2)?)?.into())?,
        0x32 => extended(6, word(package, after(at, 2)?)?)?,
        _ => return None,
    };
    // A number has 16 bits.
    if end > package.len() || first.checked_add(count)? > 0x1_0000 {
        return None;
    }
    Some(Some(Block {
        range: at..end,
        first,
        count,
        holds,
    }))
}

/// The language of a package of strings. Others can follow the first one, after semicolons.
fn language(package: &[u8]) -> Option<&[u8]> {
    let end = text_end(package, LANGUAGES, false).filter(|end| *end <= start(package))?;
    package.get(LANGUAGES..end.checked_sub(1)?)
}

/// The blocks of a package of strings, up to its end or to one that makes no sense.
fn blocks(package: &[u8]) -> impl Iterator<Item = Block> {
    let mut next = Some((start(package), 1));
    core::iter::from_fn(move || {
        let (at, first) = next?;
        let found = block(package, at, first)??;
        next = Some((found.range.end, found.first.checked_add(found.count)?));
        Some(found)
    })
}

/// What is known of a package of strings as a whole.
struct Measure {
    /// Its highest number, or 0.
    last: u16,
    /// Where its blocks end.
    end: usize,
    /// The highest number of a font, or 0.
    font: u8,
}

/// Reads all of a package of strings. `None` if it makes no sense.
fn measure(package: &[u8]) -> Option<Measure> {
    language(package)?;
    let mut end = start(package);
    let mut next = 1;
    let mut font = 0;
    for found in blocks(package) {
        end = found.range.end;
        next = found.first.checked_add(found.count)?;
        if let Holds::Font(number, _) = found.holds {
            font = number.max(font);
        }
    }
    // It was the end that stopped it, and nothing worse.
    block(package, end, next)?.is_none().then_some(())?;
    Some(Measure {
        last: u16::try_from(next.checked_sub(1)?).ok()?,
        end,
        font,
    })
}

/// The block that has a number.
fn covering(package: &[u8], number: u16) -> Option<Block> {
    let has = |block: &Block| {
        let place = u32::from(number).checked_sub(block.first);
        place.is_some_and(|place| place < block.count)
    };
    blocks(package).find(has)
}

/// Where a text among those of a block starts.
fn text_start(package: &[u8], start: usize, wide: bool, count: u32) -> Option<usize> {
    (0..count).try_fold(start, |at, _| text_end(package, at, wide))
}

/// A string of a package.
struct Text {
    /// Whether a character takes two bytes, and not one.
    wide: bool,
    /// The number of its font. It is 0 if none is named.
    font: u8,
    /// Its bytes in the package, with its 0.
    range: Range<usize>,
}

/// The string that a number stands for.
fn find(package: &[u8], mut number: u16) -> Option<Text> {
    // One that stands for another could go round in circles. After as many steps as there are
    // numbers, it does.
    for _ in 0..0x1_0000 {
        let found = covering(package, number)?;
        match found.holds {
            Holds::Same(other) => number = other,
            Holds::Texts { wide, font, start } => {
                let place = u32::from(number).checked_sub(found.first)?;
                let start = text_start(package, start, wide, place)?;
                let end = text_end(package, start, wide)?;
                return Some(Text {
                    wide,
                    font: font.unwrap_or(0),
                    range: start..end,
                });
            }
            _ => return None,
        }
    }
    None
}

/// A font of a package: its number, and where its name is.
fn fonts(package: &[u8]) -> impl Iterator<Item = (u8, Range<usize>)> {
    blocks(package).filter_map(|found| match found.holds {
        Holds::Font(number, info) => {
            let name = after(info, 6)?;
            Some((number, name..text_end(package, name, true)?))
        }
        _ => None,
    })
}

/// What a number stands for, in the form of the vectors.
fn named(package: &[u8], number: u16) -> Option<[u64; ANSWER]> {
    let found = covering(package, number)?;
    let before = u32::from(number).checked_sub(found.first)?;
    let after = found.count.checked_sub(before)?.checked_sub(1)?;
    let range = (found.range.start as u64, found.range.end as u64);
    let head = [range.0, before.into(), after.into(), range.1];
    let rest = match found.holds {
        Holds::Texts { wide, font, start } => {
            let from = text_start(package, start, wide, before)?;
            let end = text_end(package, from, wide)?;
            let font = font.unwrap_or(0).into();
            let wide = if wide { 2 } else { 1 };
            [1, wide, font, start as u64, from as u64, end as u64]
        }
        Holds::Same(other) => [2, other.into(), 0, 0, 0, 0],
        _ => [3, 0, 0, 0, 0, 0],
    };
    Some(joined(&head, &rest))
}

/// The reader.
pub(crate) struct Written;

impl Answers for Written {
    fn answer(question: Question, bytes: &[u8]) -> Option<[u64; ANSWER]> {
        let range = |range: Range<usize>| [range.start as u64, range.end as u64];
        Some(match question {
            Question::Good => is_good(bytes).then_some([0; _])?,
            Question::Package(place) => {
                let found = next(bytes, place)?;
                joined(&[found.kind.into(), found.range.end as u64], &[])
            }
            Question::Typed(kind, guid, place) => {
                has_type(bytes, place, kind, guid).then_some([0; _])?
            }
            Question::Strings => {
                let all = measure(bytes)?;
                let languages = language(bytes)?;
                let first = languages.iter().position(|byte| *byte == b';');
                let first = first.unwrap_or(languages.len());
                let ends = [languages.len(), first].map(|end| after(LANGUAGES, end));
                let [languages, first] = [ends[0]? as u64, ends[1]? as u64];
                joined(
                    &[languages, first],
                    &[all.last.into(), all.end as u64, all.font.into()],
                )
            }
            Question::Named(number) => named(bytes, number)?,
            Question::String(number) => {
                let found = find(bytes, number)?;
                let wide = if found.wide { 2 } else { 1 };
                joined(&[wide, found.font.into()], &range(found.range))
            }
            Question::Font(i) => {
                let (number, name) = fonts(bytes).nth(i)?;
                joined(&[number.into()], &range(name))
            }
            Question::Face => joined(&[text_end(bytes, 26, true)? as u64], &[]),
            Question::Layout(i) => joined(&range(layouts(bytes).nth(i)?), &[]),
        })
    }
}
