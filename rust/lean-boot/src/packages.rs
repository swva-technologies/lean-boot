// SPDX-License-Identifier: MIT
//! Lists of packages as programs give them to the HII database (UEFI 2.11, section 33.3).
//!
//! A list has a header of 20 bytes, a GUID and the length of all of it. Each package begins with
//! a word that holds its length and, above that, its kind, and one of the kind [`kind::END`] is
//! the last. Everything here reads bytes that a program may have written, so nothing is taken on
//! trust, and each function gives nothing if the bytes make no sense.

use core::ops::Range;

use lean_boot_uefi::Guid;
use lean_boot_uefi::hii::kind;

/// The bytes of a list's header.
pub const LIST: usize = 20;
/// The bytes of a package's header.
pub const PACKAGE: usize = 4;
/// Where a package of strings has its language, after its other fields.
pub const LANGUAGE: usize = 46;
/// The most bytes of a package.
pub const LONGEST: usize = (1 << 24) - 1;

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

/// A place that is some bytes after another.
fn after(at: usize, more: usize) -> Option<usize> {
    at.checked_add(more)
}

/// A package of a list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Package {
    /// Its kind.
    pub kind: u8,
    /// Its bytes in the list, with its header.
    pub range: Range<usize>,
    /// The GUID that says what it is, if its kind is [`kind::GUID`].
    pub guid: Option<Guid>,
}

/// The header of a package with this kind and length.
#[must_use]
pub fn header(kind: u8, length: usize) -> Option<[u8; PACKAGE]> {
    let [a, b, c, _] = u32::try_from(length).ok()?.to_le_bytes();
    (PACKAGE..=LONGEST)
        .contains(&length)
        .then_some([a, b, c, kind])
}

/// The length that a list's header states.
#[must_use]
pub fn length(list: &[u8]) -> Option<usize> {
    word(list, 16)
}

/// The package at a place in a list. The one at the end is a package too.
fn package(list: &[u8], at: usize) -> Option<Package> {
    let [a, b, c, kind] = bytes(list, at)?;
    let length = usize::try_from(u32::from_le_bytes([a, b, c, 0])).ok()?;
    let end = after(at, length).filter(|end| length >= PACKAGE && *end <= list.len())?;
    let guid = match kind {
        kind::GUID if length < 20 => return None,
        kind::GUID => Some(Guid(bytes(list, after(at, PACKAGE)?)?)),
        _ => None,
    };
    Some(Package {
        kind,
        range: at..end,
        guid,
    })
}

/// The package at a place in a list, or nothing at the end of the list.
#[must_use]
pub fn next(list: &[u8], at: usize) -> Option<Package> {
    package(list, at).filter(|found| found.kind != kind::END)
}

/// The packages of a list, without the one at the end.
pub fn packages(list: &[u8]) -> impl Iterator<Item = Package> {
    let mut at = LIST;
    core::iter::from_fn(move || {
        let found = next(list, at)?;
        at = found.range.end;
        Some(found)
    })
}

/// Whether a list has a package of the same type, from a place on. A GUID is a part of the type.
#[must_use]
pub fn has_type(list: &[u8], from: usize, of: &Package) -> bool {
    let mut at = from;
    while let Some(found) = next(list, at) {
        if (found.kind, found.guid) == (of.kind, of.guid) {
            return true;
        }
        at = found.range.end;
    }
    false
}

/// Whether a list makes sense: its packages fill it, the last one ends it, and those that are
/// read here can be read.
#[must_use]
pub fn is_good(list: &[u8]) -> bool {
    let mut end = LIST;
    let all = packages(list).all(|found| {
        end = found.range.end;
        let package = list.get(found.range).unwrap_or_default();
        match found.kind {
            kind::STRINGS => measure(package).is_some(),
            kind::KEYBOARD => layouts(package).is_some(),
            kind::ALL => false,
            _ => true,
        }
    });
    let last = package(list, end);
    all && last.is_some_and(|last| last.kind == kind::END && last.range.end == list.len())
}

/// The keyboard layouts of a package, each with its bytes in the package and its GUID.
#[must_use]
pub fn layouts(package: &[u8]) -> Option<impl Iterator<Item = (Range<usize>, Guid)> + '_> {
    let count = half(package, PACKAGE)?;
    let layout = move |at: &mut usize| {
        let length = half(package, *at)?;
        let end = after(*at, length.into()).filter(|end| length >= 23 && *end <= package.len())?;
        let guid = Guid(bytes(package, after(*at, 2)?)?);
        let range = *at..end;
        *at = end;
        Some((range, guid))
    };
    let first = PACKAGE.saturating_add(2);
    let mut at = first;
    for _ in 0..count {
        layout(&mut at)?;
    }
    let mut at = first;
    Some((0..count).map_while(move |_| layout(&mut at)))
}

/// What a block of a package of strings holds. Its numbers stand for its strings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Holds {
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
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    /// Its bytes in the package.
    pub range: Range<usize>,
    /// Its first number.
    pub first: u32,
    /// How many numbers it has.
    pub count: u32,
    /// What it holds.
    pub holds: Holds,
}

/// The byte after a text and its 0.
#[must_use]
pub fn text_end(from: &[u8], mut at: usize, wide: bool) -> Option<usize> {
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
#[must_use]
pub fn language(package: &[u8]) -> Option<&[u8]> {
    let end = text_end(package, LANGUAGE, false).filter(|end| Some(*end) <= word(package, 8))?;
    package.get(LANGUAGE..end.checked_sub(1)?)
}

/// Whether a language, as a program names it, is the first one of these. Case does not matter.
#[must_use]
pub fn is_language(languages: &[u8], wanted: &[u8]) -> bool {
    let first = languages.split(|byte| *byte == b';').next();
    first.is_some_and(|first| first.eq_ignore_ascii_case(wanted))
}

/// The blocks of a package of strings, up to its end or to one that makes no sense.
pub fn blocks(package: &[u8]) -> impl Iterator<Item = Block> {
    let mut next = word(package, 8).map(|at| (at, 1));
    core::iter::from_fn(move || {
        let (at, first) = next?;
        let found = block(package, at, first)??;
        next = Some((found.range.end, found.first.checked_add(found.count)?));
        Some(found)
    })
}

/// What is known of a package of strings as a whole.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Measure {
    /// Its highest number, or 0.
    pub last: u16,
    /// Where its blocks end.
    pub end: usize,
    /// A number that no font has, if one is left.
    pub font: Option<u8>,
}

/// Reads all of a package of strings. `None` if it makes no sense.
#[must_use]
pub fn measure(package: &[u8]) -> Option<Measure> {
    language(package)?;
    let mut end = word(package, 8)?;
    let mut next = 1;
    let mut fonts = [false; 256];
    // Without a number, a string has the font 0.
    fonts[0] = true;
    for found in blocks(package) {
        end = found.range.end;
        next = found.first.checked_add(found.count)?;
        if let Holds::Font(number, _) = found.holds {
            *fonts.get_mut(usize::from(number))? = true;
        }
    }
    // It was the end that stopped it, and nothing worse.
    block(package, end, next)?.is_none().then_some(())?;
    Some(Measure {
        last: u16::try_from(next.checked_sub(1)?).ok()?,
        end,
        font: (0..=255).zip(fonts).find(|(_, used)| !used).map(|(i, _)| i),
    })
}

/// The block that has a number.
#[must_use]
pub fn covering(package: &[u8], number: u16) -> Option<Block> {
    let has = |block: &Block| {
        let place = u32::from(number).checked_sub(block.first);
        place.is_some_and(|place| place < block.count)
    };
    blocks(package).find(has)
}

/// Where a text among those of a block starts.
#[must_use]
pub fn text_start(package: &[u8], start: usize, wide: bool, count: u32) -> Option<usize> {
    (0..count).try_fold(start, |at, _| text_end(package, at, wide))
}

/// A string of a package.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Text {
    /// Whether a character takes two bytes, and not one.
    pub wide: bool,
    /// The number of its font. It is 0 if none is named.
    pub font: u8,
    /// Its bytes in the package, without its 0.
    pub range: Range<usize>,
}

/// The string that a number stands for.
#[must_use]
pub fn find(package: &[u8], mut number: u16) -> Option<Text> {
    // One that stands for another could go round in circles. After as many steps as there are
    // numbers, it does.
    for _ in 0..=measure(package)?.last {
        let found = covering(package, number)?;
        match found.holds {
            Holds::Same(other) => number = other,
            Holds::Texts { wide, font, start } => {
                let place = u32::from(number).checked_sub(found.first)?;
                let start = text_start(package, start, wide, place)?;
                let end = text_end(package, start, wide)?;
                let end = end.checked_sub(if wide { 2 } else { 1 })?;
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

/// A font as a package has it: its size and its style, and where its name is, with the 0.
pub fn fonts(package: &[u8]) -> impl Iterator<Item = (u8, [u8; 6], Range<usize>)> {
    blocks(package).filter_map(|found| match found.holds {
        Holds::Font(number, info) => {
            let name = after(info, 6)?;
            let end = text_end(package, name, true)?;
            Some((number, bytes(package, info)?, name..end))
        }
        _ => None,
    })
}

/// The font of a package of a font, in the same form.
#[must_use]
pub fn font(package: &[u8]) -> Option<([u8; 6], Range<usize>)> {
    let [a, b] = bytes(package, 14)?;
    let [c, d, e, f] = bytes(package, 22)?;
    Some(([a, b, c, d, e, f], 26..text_end(package, 26, true)?))
}

#[cfg(test)]
#[allow(
    clippy::unwrap_used,
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing
)]
mod tests {
    extern crate std;
    use super::*;
    use std::vec::Vec;

    /// A package of strings in a language, with these blocks.
    fn strings(language: &[u8], blocks: &[u8]) -> Vec<u8> {
        let offset = u32::try_from(LANGUAGE + language.len() + 1).unwrap();
        let mut package = std::vec![0; 4];
        package.extend(offset.to_le_bytes());
        package.extend(offset.to_le_bytes());
        package.extend([0; 32]);
        package.extend([1, 0]);
        package.extend(language);
        package.push(0);
        package.extend(blocks);
        let head = header(kind::STRINGS, package.len()).unwrap();
        package[..4].copy_from_slice(&head);
        package
    }

    fn list(packages: &[&[u8]]) -> Vec<u8> {
        let mut list = std::vec![7; 16];
        let length: usize = packages.iter().map(|package| package.len()).sum();
        list.extend(u32::try_from(length + 24).unwrap().to_le_bytes());
        packages.iter().for_each(|package| list.extend(*package));
        list.extend([4, 0, 0, kind::END]);
        list
    }

    const BLOCKS: &[u8] =
        b"\x10one\0\x31\x40\x0f\0\x05\x0c\0\x01\0\0\0F\0\0\0\x13\x05\x03\0two\0\0four\0\
        \x20\x02\0\x22\x02\x21\x03\0\x15\x05\xe9\0\0\0\x30\x99\x05ab\x16\x02\0x\0\0\0y\0\0\0\0";

    fn text(package: &[u8], number: u16) -> Option<(&[u8], u8)> {
        find(package, number).map(|text| (&package[text.range], text.font))
    }

    #[test]
    fn numbers_stand_for_strings() {
        let package = strings(b"en-US;fr;de", BLOCKS);
        let wanted: [Option<(&[u8], u8)>; 15] = [
            None,
            Some((b"one", 0)),
            Some((b"two", 5)),
            Some((b"", 5)),
            Some((b"four", 5)),
            // The same as the second.
            Some((b"two", 5)),
            None,
            None,
            None,
            None,
            None,
            Some((b"\xe9\0", 5)),
            Some((b"x\0", 0)),
            Some((b"y\0", 0)),
            None,
        ];
        for (number, wanted) in (0..).zip(wanted) {
            assert_eq!(text(&package, number), wanted, "{number}");
        }
        let measured = measure(&package).unwrap();
        assert_eq!((measured.last, measured.font), (13, Some(1)));
        assert_eq!(measured.end + 1, package.len());
        assert_eq!(fonts(&package).count(), 1);
        assert_eq!(language(&package), Some(&b"en-US;fr;de"[..]));
        assert!(is_language(b"en-US;fr", b"EN-us"));
        assert!(!is_language(b"en-US;fr", b"en") && !is_language(b"en;fr", b"en;fr"));
    }

    #[test]
    fn a_string_can_stand_for_another_that_does_too() {
        let mut blocks = b"\x10a\0".to_vec();
        for number in 1..=300_u16 {
            blocks.push(0x20);
            blocks.extend(number.to_le_bytes());
        }
        blocks.push(0);
        let package = strings(b"en", &blocks);
        assert_eq!(text(&package, 301), Some((&b"a"[..], 0)));
        assert_eq!(text(&package, 302), None);
    }

    #[test]
    fn a_circle_of_strings_ends() {
        let package = strings(b"en", b"\x20\x02\0\x20\x01\0\0");
        assert_eq!(find(&package, 1), None);
        assert_eq!(measure(&package).map(|m| m.last), Some(2));
    }

    #[test]
    fn no_changed_or_missing_byte_does_harm() {
        let good = list(&[
            &strings(b"en-US", BLOCKS),
            &[
                0x16, 0, 0, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 2,
            ],
            &strings(b"fr", b"\x14a\0\0\0\0"),
        ]);
        assert!(is_good(&good));
        assert_eq!(packages(&good).count(), 3);
        let look = |list: &[u8]| {
            let _ = is_good(list);
            for found in packages(list) {
                let package = &list[found.range];
                let _ = (measure(package), layouts(package).map(Iterator::count));
                for number in 0..20 {
                    if let Some(text) = find(package, number) {
                        let _ = &package[text.range];
                    }
                }
                fonts(package).for_each(|(_, _, name)| drop(package[name].to_vec()));
            }
        };
        for i in 0..good.len() {
            assert!(!is_good(&good[..i]));
            look(&good[..i]);
            for value in [0, 1, 2, 0x10, 0x16, 0x21, 0x31, 0x7f, 0xdf, 0xff] {
                let mut bad = good.clone();
                bad[i] = value;
                look(&bad);
            }
        }
    }

    #[test]
    fn layouts_have_guids() {
        let mut package = std::vec![0, 0, 0, kind::KEYBOARD, 2, 0];
        for i in [1, 2] {
            package.extend([23, 0]);
            package.extend([i; 16]);
            package.extend([0; 5]);
        }
        let found: Vec<_> = layouts(&package)
            .unwrap()
            .map(|(r, g)| (r, g.0[0]))
            .collect();
        assert_eq!(found, [(6..29, 1), (29..52, 2)]);
        package.pop();
        assert!(layouts(&package).is_none());
    }

    #[test]
    fn too_many_numbers_are_refused() {
        assert_eq!(
            measure(&strings(b"en", b"\x21\xff\xff\0")).map(|m| m.last),
            Some(0xffff)
        );
        assert_eq!(measure(&strings(b"en", b"\x21\xff\xff\x22\x01\0")), None);
    }
}
