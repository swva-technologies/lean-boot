// SPDX-License-Identifier: MIT
//! Lists of packages as programs give them to the HII database (UEFI 2.11, section 33.3).
//!
//! The answers come from Lean code, `LeanBoot.Core.Hii`, that `build.rs` compiles and links. It is
//! proved to do what `LeanBoot.Spec.Hii` says, and so to keep every promise of
//! `LeanBoot.Hii.Promise`. The bytes may be any at all. A package of strings or of keyboard layouts
//! is read by itself, and places in it count from its start.

#![no_std]
#![allow(unsafe_code)]

use core::ops::Range;

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The bytes of a list's header, a GUID and the length of all of the list.
pub const LIST: usize = 20;
/// The bytes of a package's header.
pub const PACKAGE: usize = 4;
/// Where a package of strings has its languages.
pub const LANGUAGES: usize = 46;
/// The kind of the package that ends a list.
pub const END: u8 = 0xdf;
/// The most bytes of a package.
const LONGEST: usize = (1 << 24) - 1;
/// The words that the core works in.
const WORDS: usize = 32;
/// The words of the longest answer.
const ANSWER: usize = 10;

/// What the core can be asked.
#[derive(Clone, Copy)]
enum Question {
    Good,
    Package(usize),
    Typed(u8, [u64; 2], usize),
    Strings,
    Named(u16),
    String(u16),
    Font(usize),
    Face,
    Layout(usize, usize),
}

/// Asks the core something about these bytes.
fn ask(question: Question, bytes: &[u8]) -> Option<[u64; ANSWER]> {
    use Question as Q;
    use linked as l;
    let mut words = [0; WORDS];
    let (n, w) = (bytes.len() as u64, WORDS as u64);
    let (from, to) = (bytes.as_ptr(), words.as_mut_ptr());
    // SAFETY: the core loads only from the `n` bytes and touches only the 32 words. Both facts are
    // proved in Lean. The two cannot overlap, and nothing keeps either pointer.
    unsafe {
        match question {
            Q::Good => l::lean_boot_hii_good(n, w, from, to),
            Q::Package(place) => l::lean_boot_hii_package(n, w, place as u64, from, to),
            Q::Typed(kind, [low, high], place) => {
                l::lean_boot_hii_typed(n, w, kind.into(), low, high, place as u64, from, to)
            }
            Q::Strings => l::lean_boot_hii_strings(n, w, from, to),
            Q::Named(number) => l::lean_boot_hii_named(n, w, number.into(), from, to),
            Q::String(number) => l::lean_boot_hii_string(n, w, number.into(), from, to),
            Q::Font(place) => l::lean_boot_hii_font(n, w, place as u64, from, to),
            Q::Face => l::lean_boot_hii_face(n, w, from, to),
            Q::Layout(i, place) => l::lean_boot_hii_layout(n, w, i as u64, place as u64, from, to),
        }
    };
    let (status, answer) = words.split_first()?;
    (*status != 0).then_some(*answer.first_chunk()?)
}

/// A place in the bytes. The core gives none that is not inside, or at the end.
fn at(place: u64) -> usize {
    usize::try_from(place).unwrap_or(usize::MAX)
}

/// The bytes at a place.
fn read<const N: usize>(from: &[u8], place: usize) -> Option<[u8; N]> {
    from.get(place..)?.first_chunk().copied()
}

/// The bytes of a GUID.
pub type Guid = [u8; 16];

/// A package of a list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Package {
    /// Its kind.
    pub kind: u8,
    /// Its bytes in the list, with its header.
    pub range: Range<usize>,
    /// The GUID that is a part of its type, if it has one.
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

/// The length that a list's header states. [`is_good`] is only true of so many bytes.
#[must_use]
pub fn length(list: &[u8]) -> Option<usize> {
    usize::try_from(u32::from_le_bytes(read(list, 16)?)).ok()
}

/// Whether a list makes sense: its packages fill it, the last one ends it, and the strings and
/// keyboard layouts among them can be read.
#[must_use]
pub fn is_good(list: &[u8]) -> bool {
    ask(Question::Good, list).is_some()
}

/// The package at a place in a list, or nothing at the end of the list.
#[must_use]
pub fn next(list: &[u8], place: usize) -> Option<Package> {
    let [kind, end, ..] = ask(Question::Package(place), list)?;
    let kind = u8::try_from(kind).ok().filter(|kind| *kind != END)?;
    let guid = if kind == 1 {
        Some(read(list, place.checked_add(PACKAGE)?)?)
    } else {
        None
    };
    Some(Package {
        kind,
        range: place..at(end),
        guid,
    })
}

/// The packages of a list, without the one at the end.
pub fn packages(list: &[u8]) -> impl Iterator<Item = Package> {
    let mut place = LIST;
    core::iter::from_fn(move || {
        let found = next(list, place)?;
        place = found.range.end;
        Some(found)
    })
}

/// Whether a list has a package of a type, from a place on.
#[must_use]
pub fn has_type(list: &[u8], from: usize, kind: u8, guid: Option<Guid>) -> bool {
    let guid = u128::from_le_bytes(guid.unwrap_or_default());
    let [low, high] = [guid & u128::from(u64::MAX), guid >> 64];
    let halves = [low, high].map(|half| u64::try_from(half).unwrap_or(0));
    ask(Question::Typed(kind, halves, from), list).is_some()
}

/// The keyboard layouts of a package, each with its bytes in the package and its GUID.
pub fn layouts(package: &[u8]) -> impl Iterator<Item = (Range<usize>, Guid)> + '_ {
    let mut place = 6;
    (0..).map_while(move |i| {
        let [end, ..] = ask(Question::Layout(i, place), package)?;
        let found = (place..at(end), read(package, place.checked_add(2)?)?);
        place = at(end);
        Some(found)
    })
}

/// A package of strings as a whole.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Strings<'p> {
    /// Its languages, with semicolons between them.
    pub languages: &'p [u8],
    /// The first of them.
    pub language: &'p [u8],
    /// Its highest number, or 0.
    pub last: u16,
    /// Where its blocks end.
    pub end: usize,
    /// The highest number of a font, or 0.
    pub font: u8,
}

/// Reads all of a package of strings. `None` if it makes no sense.
#[must_use]
pub fn strings(package: &[u8]) -> Option<Strings<'_>> {
    let [languages, language, numbers, end, font, ..] = ask(Question::Strings, package)?;
    Some(Strings {
        languages: package.get(LANGUAGES..at(languages))?,
        language: package.get(LANGUAGES..at(language))?,
        last: u16::try_from(numbers.checked_sub(1)?).ok()?,
        end: at(end),
        font: u8::try_from(font).ok()?,
    })
}

/// What a number stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Holds {
    /// A text of a block of them.
    Text {
        /// Whether a character takes two bytes, and not one.
        wide: bool,
        /// The number of their font, or 0.
        font: u8,
        /// Where the first one of the block starts.
        start: usize,
        /// The bytes of this one, with its 0.
        text: Range<usize>,
    },
    /// The same string as this number.
    Same(u16),
    /// Nothing: the number is left out.
    Nothing,
}

/// The block of a number, and what the number stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Named {
    /// The bytes of the block in the package.
    pub block: Range<usize>,
    /// How many numbers of the block come before this one.
    pub before: u32,
    /// How many come after it.
    pub after: u32,
    /// What it stands for.
    pub holds: Holds,
}

/// What a number of a package stands for.
#[must_use]
pub fn named(package: &[u8], number: u16) -> Option<Named> {
    let [
        place,
        first,
        kind,
        font,
        from,
        count,
        next,
        wide,
        start,
        end,
    ] = ask(Question::Named(number), package)?;
    let before = u64::from(number).checked_sub(first)?;
    let after = count.checked_sub(before)?.checked_sub(1)?;
    Some(Named {
        block: at(place)..at(next),
        before: u32::try_from(before).ok()?,
        after: u32::try_from(after).ok()?,
        holds: match kind {
            2 => Holds::Text {
                wide: wide == 2,
                font: u8::try_from(font).ok()?,
                start: at(from),
                text: at(start)..at(end),
            },
            3 => Holds::Same(u16::try_from(from).ok()?),
            _ => Holds::Nothing,
        },
    })
}

/// A string of a package.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Text {
    /// Whether a character takes two bytes, and not one.
    pub wide: bool,
    /// The number of its font. It is 0 if none is named.
    pub font: u8,
    /// Its bytes in the package, with its 0.
    pub range: Range<usize>,
}

/// The string that a number stands for, perhaps by standing for another number.
#[must_use]
pub fn string(package: &[u8], number: u16) -> Option<Text> {
    let [wide, font, start, end, ..] = ask(Question::String(number), package)?;
    Some(Text {
        wide: wide == 2,
        font: u8::try_from(font).ok()?,
        range: at(start)..at(end),
    })
}

/// A font as a package has it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Font {
    /// Its number in the package. It is 0 for a package that is one font.
    pub number: u8,
    /// Its size and its style.
    pub form: [u8; 6],
    /// The bytes of its name, with the 0.
    pub name: Range<usize>,
}

/// The fonts of a package of strings.
pub fn fonts(package: &[u8]) -> impl Iterator<Item = Font> {
    let mut place = 0;
    core::iter::from_fn(move || {
        let [number, form, end, next, ..] = ask(Question::Font(place), package)?;
        place = at(next);
        Some(Font {
            number: u8::try_from(number).ok()?,
            form: read(package, at(form))?,
            name: at(form).checked_add(6)?..at(end),
        })
    })
}

/// The font that a package is, if its kind is that.
#[must_use]
pub fn font(package: &[u8]) -> Option<Font> {
    let [end, ..] = ask(Question::Face, package)?;
    let [a, b] = read(package, 14)?;
    let [c, d, e, f] = read(package, 22)?;
    Some(Font {
        number: 0,
        form: [a, b, c, d, e, f],
        name: 26..at(end),
    })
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

    /// A package of strings in English, with these blocks.
    fn package(blocks: &[u8]) -> Vec<u8> {
        let mut package = std::vec![0; 46];
        package[8] = 49;
        package.extend(b"en\0");
        package.extend(blocks);
        let head = header(4, package.len()).unwrap();
        package[..4].copy_from_slice(&head);
        package
    }

    // What takes the specification long to say.
    #[test]
    fn a_string_can_stand_for_another_that_does_too() {
        let mut blocks = b"\x10a\0".to_vec();
        for number in 1..=300_u16 {
            blocks.push(0x20);
            blocks.extend(number.to_le_bytes());
        }
        blocks.push(0);
        let package = package(&blocks);
        let found = string(&package, 301).unwrap();
        assert_eq!((&package[found.range], found.font), (&b"a\0"[..], 0));
        assert_eq!(string(&package, 302), None);
    }

    #[test]
    fn a_circle_of_strings_ends() {
        let package = package(b"\x20\x02\0\x20\x01\0\0");
        assert_eq!(string(&package, 1), None);
        assert_eq!(strings(&package).map(|all| all.last), Some(2));
        assert_eq!(named(&package, 1).unwrap().holds, Holds::Same(2));
    }

    #[test]
    fn too_many_numbers_are_refused() {
        let last = |blocks| strings(&package(blocks)).map(|all| all.last);
        assert_eq!(last(b"\x21\xff\xff\0"), Some(0xffff));
        assert_eq!(last(b"\x21\xff\xff\x22\x01\0"), None);
    }

    #[test]
    fn a_header_has_room_for_24_bits() {
        assert_eq!(header(4, 0x1_0203), Some([3, 2, 1, 4]));
        assert_eq!((header(4, 3), header(4, 1 << 24)), (None, None));
    }

    #[test]
    fn layouts_and_fonts_have_their_contents() {
        let mut layouts = std::vec![0, 0, 0, 9, 2, 0];
        for i in [1, 2] {
            layouts.extend([23, 0]);
            layouts.extend([i; 16]);
            layouts.extend([0; 5]);
        }
        let found: Vec<_> = super::layouts(&layouts).collect();
        assert_eq!(found, [(6..29, [1; 16]), (29..52, [2; 16])]);
        let package = package(b"\x31\x40\x0f\0\x05\x0c\0\x01\0\0\0F\0\0\0\0");
        let form = [0x0c, 0, 1, 0, 0, 0];
        let font = Font {
            number: 5,
            form,
            name: 60..64,
        };
        assert_eq!(fonts(&package).collect::<Vec<_>>(), [font]);
        assert_eq!(strings(&package).unwrap().font, 5);
    }
}
