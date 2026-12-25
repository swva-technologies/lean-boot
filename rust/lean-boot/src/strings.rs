// SPDX-License-Identifier: MIT
//! `EFI_HII_STRING_PROTOCOL` (UEFI 2.11, section 34.3): the strings of a list of packages.
//!
//! A list has a package of strings for each language, and a number stands for the same string in
//! each of them. A new string takes a number in all of them. In the other languages it is empty
//! until a program sets it, as in EDK II.

use core::cell::Cell;
use core::ops::Range;

use lean_boot_memory::Kind as Memory;
use lean_boot_packages::{self as packages, Holds, LANGUAGES, LIST, PACKAGE};
use lean_boot_uefi::hii::{self, Strings, kind, news};
use lean_boot_uefi::{Address, Handle, Status};

use crate::devices::publish;
use crate::hii::{List, Writer, build, fits, replace, tell, wide};
use crate::pointers::{PART, Reach};
use crate::protocols::{install, protocol};
use crate::services::serve;
use crate::state::State;

/// The most bytes of the languages that a program names.
const LONGEST: usize = 128;
/// The window of characters of a new package: what EDK II has, and nothing here uses.
const WINDOW: [u16; 16] = [
    0, 0x80, 0x100, 0x300, 0x2000, 0x2080, 0x2100, 0x3000, 0x80, 0xc0, 0x400, 0x600, 0x900, 0x3040,
    0x30a0, 0xff00,
];

/// Makes the protocol, on the handle of the database.
pub(crate) fn make(s: &mut State, handle: Handle) -> Result<(), Status> {
    let interface = Strings {
        new,
        get,
        set,
        languages,
        secondary,
    };
    let interface = publish(s, interface)?;
    install(s, Some(handle), protocol(hii::STRING), interface).map(drop)
}

/// A language that a program names.
struct Language {
    bytes: [u8; LONGEST],
    length: usize,
}

impl Language {
    fn read(reach: &Reach, at: Address) -> Result<Self, Status> {
        let mut bytes = [0; LONGEST];
        for (length, to) in bytes.iter_mut().enumerate() {
            let byte = reach.load(at.saturating_add(wide(length)))?;
            if byte == 0 {
                return Ok(Self { bytes, length });
            }
            *to = byte;
        }
        Err(Status::INVALID_PARAMETER)
    }

    fn get(&self) -> &[u8] {
        self.bytes.get(..self.length).unwrap_or_default()
    }
}

/// A string of a program: its address, and its bytes with its 0.
#[derive(Clone, Copy)]
struct Wide {
    at: Address,
    size: u64,
}

impl Wide {
    fn read(reach: &Reach, at: Address) -> Result<Self, Status> {
        let mut size: u64 = 0;
        loop {
            let (part, count) = reach.text(at.saturating_add(size))?;
            let end = part
                .iter()
                .take(count.min(PART))
                .position(|unit| *unit == 0);
            let units = end.map_or(count, |end| end.saturating_add(1));
            size = size.saturating_add(wide(units).saturating_mul(2));
            if end.is_some() {
                return Ok(Self { at, size });
            }
        }
    }
}

/// A font that a program names in an `EFI_FONT_INFO`: its size and style in the form of a
/// package, and its name.
#[derive(Clone, Copy)]
struct Font {
    form: [u8; 6],
    name: Wide,
}

impl Font {
    /// Reads one. There is none at the address 0. It must be a font that the database has.
    fn read(s: &State, at: Address) -> Result<Option<Self>, Status> {
        if at == 0 {
            return Ok(None);
        }
        let [a, b, c, d]: [u8; 4] = s.reach.load::<u32>(at)?.to_le_bytes();
        let [e, f] = s.reach.load::<u16>(at.saturating_add(4))?.to_le_bytes();
        let font = Self {
            form: [e, f, a, b, c, d],
            name: Wide::read(&s.reach, at.saturating_add(6))?,
        };
        let name = s.reach.bytes(font.name.at, font.name.size)?;
        for list in s.packages.all() {
            let bytes = s.reach.bytes(list.at, list.size)?;
            for found in packages::packages(bytes) {
                let package = bytes.get(found.range).unwrap_or_default();
                let known = match found.kind {
                    kind::FONT => {
                        packages::font(package).is_some_and(|known| font.is(&known, package, name))
                    }
                    kind::STRINGS => font.number(package, name).is_some(),
                    _ => false,
                };
                if known {
                    return Ok(Some(font));
                }
            }
        }
        Err(Status::INVALID_PARAMETER)
    }

    /// Whether it is a font of a package.
    fn is(&self, known: &packages::Font, package: &[u8], name: &[u8]) -> bool {
        known.form == self.form && package.get(known.name.clone()) == Some(name)
    }

    /// Its number in a package of strings.
    fn number(&self, package: &[u8], name: &[u8]) -> Option<u8> {
        packages::fonts(package)
            .find(|known| self.is(known, package, name))
            .map(|known| known.number)
    }
}

/// A block of strings that has only blank ones.
fn blanks(w: &mut Writer<'_>, count: u32) -> Result<(), Status> {
    if count == 0 {
        return Ok(());
    }
    let short = u16::try_from(count).map_err(|_| Status::OUT_OF_RESOURCES)?;
    w.put(&[0x16])?;
    w.put(&short.to_le_bytes())?;
    w.zeros(u64::from(count).saturating_mul(2))
}

/// A block with one string, perhaps after a block that says what its font is.
fn add(w: &mut Writer<'_>, text: Wide, font: Numbered) -> Result<(), Status> {
    if let Numbered::New(number, font) = font {
        let size = u16::try_from(font.name.size.saturating_add(11));
        let size = size.map_err(|_| Status::INVALID_PARAMETER)?;
        w.put(&[0x31, 0x40])?;
        w.put(&size.to_le_bytes())?;
        w.put(&[number])?;
        w.put(&font.form)?;
        w.copy(font.name.at, font.name.size)?;
    }
    match font {
        Numbered::None => w.put(&[0x14])?,
        Numbered::Old(number) | Numbered::New(number, _) => w.put(&[0x15, number])?,
    }
    w.copy(text.at, text.size)
}

/// The font of a string in a package.
#[derive(Clone, Copy)]
enum Numbered {
    /// It names none.
    None,
    /// The package has the font, with this number.
    Old(u8),
    /// The package does not have the font yet. It gets this number.
    New(u8, Font),
}

impl Numbered {
    fn of(reach: &Reach, package: &[u8], font: Option<Font>) -> Result<Self, Status> {
        let Some(font) = font else {
            return Ok(Self::None);
        };
        let name = reach.bytes(font.name.at, font.name.size)?;
        if let Some(number) = font.number(package, name) {
            return Ok(Self::Old(number));
        }
        let free = packages::strings(package).and_then(|all| all.font.checked_add(1));
        Ok(Self::New(free.ok_or(Status::OUT_OF_RESOURCES)?, font))
    }
}

/// The packages of strings of a list, and where each one is in the list.
fn all<'s>(
    s: &'s State,
    list: &List,
) -> Result<impl Iterator<Item = (Range<usize>, &'s [u8])>, Status> {
    let bytes = s.reach.bytes(list.at, list.size)?;
    let strings = packages::packages(bytes).filter(|found| found.kind == kind::STRINGS);
    Ok(strings.filter_map(|found| Some((found.range.clone(), bytes.get(found.range)?))))
}

/// Whether a package is for a language.
fn is_for(package: &[u8], wanted: &Language) -> bool {
    packages::strings(package).is_some_and(|all| all.language.eq_ignore_ascii_case(wanted.get()))
}

/// The languages of a package.
fn languages_of(package: &[u8]) -> &[u8] {
    packages::strings(package).map_or(&[], |all| all.languages)
}

/// Writes a list again, and changes its packages of strings. `change` writes what comes after
/// the header of the package at a place.
fn again(
    w: &mut Writer<'_>,
    list: &List,
    change: impl Fn(&mut Writer<'_>, &Range<usize>, Address) -> Result<bool, Status>,
) -> Result<(), Status> {
    let mut place = LIST;
    while let Some(found) = packages::next(w.reach.bytes(list.at, list.size)?, place) {
        place = found.range.end;
        let at = list.at.saturating_add(wide(found.range.start));
        let mut done = false;
        if found.kind == kind::STRINGS {
            let start = w.length;
            w.package(found.kind, |w| {
                done = change(w, &found.range, at)?;
                Ok(())
            })?;
            if !done {
                w.length = start;
            }
        }
        if !done {
            w.copy(at, wide(found.range.len()))?;
        }
    }
    Ok(())
}

/// `NewString`.
extern "efiapi" fn new(
    _this: Address,
    handle: hii::List,
    number: Address,
    language: Address,
    language_name: Address,
    text: Address,
    font: Address,
) -> Status {
    // Where a package for a new language starts.
    let fresh = Cell::new(None);
    let done = serve(|s| {
        s.reach.can_store::<u16>(number)?;
        let wanted = Language::read(&s.reach, language)?;
        let text = Wide::read(&s.reach, text)?;
        let list = s.packages.list(handle)?;
        let font = Font::read(s, font)?;
        // The highest number so far, and the package for the language.
        let mut last = 0;
        let mut home = None;
        for (range, package) in all(s, &list)? {
            let all = packages::strings(package).ok_or(Status::INVALID_PARAMETER)?;
            last = last.max(all.last);
            if home.is_none() && is_for(package, &wanted) {
                home = Some(range.start);
            }
        }
        let name = match home {
            Some(_) => None,
            None => Some(Wide::read(&s.reach, language_name)?),
        };
        if name.is_some() {
            // The first number of a new package is its language's name.
            last = last.max(1);
        }
        let new = last.checked_add(1).ok_or(Status::OUT_OF_RESOURCES)?;
        let block = build(s, list.at, |w| {
            again(w, &list, |w, range, at| {
                let package = w.reach.bytes(at, wide(range.len()))?;
                let all = packages::strings(package).ok_or(Status::INVALID_PARAMETER)?;
                let (own, end) = (all.last, all.end);
                let is_home = home == Some(range.start);
                let font = if is_home { font } else { None };
                let font = Numbered::of(w.reach, package, font)?;
                w.copy(
                    at.saturating_add(wide(PACKAGE)),
                    wide(end.saturating_sub(PACKAGE)),
                )?;
                let missing = last.saturating_sub(own).into();
                if is_home {
                    blanks(w, missing)?;
                    add(w, text, font)?;
                } else {
                    blanks(w, missing.saturating_add(1))?;
                }
                w.put(&[0]).map(|()| true)
            })?;
            let Some(name) = name else {
                return Ok(());
            };
            fresh.set(Some(w.length));
            w.package(kind::STRINGS, |w| {
                let size = LANGUAGES.saturating_add(wanted.length).saturating_add(1);
                let size = u32::try_from(size).unwrap_or(0).to_le_bytes();
                w.put(&size)?;
                w.put(&size)?;
                for unit in WINDOW {
                    w.put(&unit.to_le_bytes())?;
                }
                w.put(&[1, 0])?;
                w.put(wanted.get())?;
                w.put(&[0])?;
                add(w, name, Numbered::None)?;
                blanks(w, last.saturating_sub(1).into())?;
                add(
                    w,
                    text,
                    font.map_or(Numbered::None, |f| Numbered::New(1, f)),
                )?;
                w.put(&[0])
            })
        })?;
        replace(s, handle, block)?;
        s.reach.store(number, new)
    });
    if done == Status::SUCCESS
        && let Some(start) = fresh.get()
    {
        tell(handle, news::NEW, start, |_, _| true);
    }
    done
}

/// Gives a program the font of a string, in pool memory that the program frees.
fn give_font(s: &mut State, package: Address, size: u64, number: u8) -> Result<Address, Status> {
    let bytes = s.reach.bytes(package, size)?;
    let font = packages::fonts(bytes).find(|known| known.number == number);
    let Some(packages::Font { form, name, .. }) = font else {
        return Ok(0);
    };
    let [a, b, c, d, e, f] = form;
    let length = wide(name.len());
    let at = s
        .memory
        .allocate_pool(Memory::BOOT_DATA, length.saturating_add(6))?;
    s.reach.store(at, [c, d, e, f, a, b])?;
    let from = package.saturating_add(wide(name.start));
    s.reach.copy(from, at.saturating_add(6), length)?;
    Ok(at)
}

/// `GetString`.
extern "efiapi" fn get(
    _this: Address,
    language: Address,
    handle: hii::List,
    number: u16,
    buffer: Address,
    size: Address,
    font_place: Address,
) -> Status {
    serve(|s| {
        let wanted = Language::read(&s.reach, language)?;
        let room: u64 = s.reach.load(size)?;
        if number == 0 || (room != 0 && buffer == 0) {
            return Err(Status::INVALID_PARAMETER);
        }
        if font_place != 0 {
            s.reach.can_store::<Address>(font_place)?;
        }
        let list = s.packages.list(handle)?;
        let mut elsewhere = false;
        let mut found = None;
        for (range, package) in all(s, &list)? {
            if let Some(text) = packages::string(package, number) {
                if is_for(package, &wanted) {
                    found = Some((range, text));
                    break;
                }
                elsewhere = true;
            }
        }
        let (range, text) = found.ok_or(if elsewhere {
            Status::INVALID_LANGUAGE
        } else {
            Status::NOT_FOUND
        })?;
        let package = list.at.saturating_add(wide(range.start));
        // With its 0.
        let units = wide(text.range.len() >> usize::from(text.wide));
        let needed = units.saturating_mul(2);
        fits(s, size, needed, buffer)?;
        if font_place != 0 {
            let font = give_font(s, package, wide(range.len()), text.font)?;
            s.reach.store(font_place, font)?;
        }
        let from = package.saturating_add(wide(text.range.start));
        if text.wide {
            return s.reach.copy(from, buffer, needed);
        }
        // A character of one byte. What SCSU could say besides is not looked at, as in EDK II.
        for i in 0..units {
            let unit: u8 = s.reach.load(from.saturating_add(i))?;
            s.reach
                .store(buffer.saturating_add(i << 1), u16::from(unit))?;
        }
        Ok(())
    })
}

/// Writes the blocks of a package with another string for a number. What stands around the
/// string in its block stays, in blocks of its own.
fn exchange(
    w: &mut Writer<'_>,
    at: Address,
    size: u64,
    number: u16,
    text: Wide,
    font: Option<Font>,
) -> Result<bool, Status> {
    let package = w.reach.bytes(at, size)?;
    let wrong = Status::INVALID_PARAMETER;
    let end = packages::strings(package).ok_or(wrong)?.end;
    let found = packages::named(package, number).ok_or(Status::NOT_FOUND)?;
    let block = found.block;
    // Without another font the string keeps the one it has.
    let new = match (font, packages::string(package, number)) {
        (None, Some(old)) if old.font != 0 => Numbered::Old(old.font),
        _ => Numbered::of(w.reach, package, font)?,
    };
    let texts = match found.holds {
        Holds::Text {
            wide,
            font,
            start,
            text: old,
        } => Some((wide, font, start..old.start, old.end..block.end)),
        _ => None,
    };
    let part = |w: &mut Writer<'_>, count: u32, is_first: bool| {
        if count == 0 {
            return Ok(());
        }
        let count = u16::try_from(count).unwrap_or(u16::MAX).to_le_bytes();
        let Some((wide_text, font, first, rest)) = &texts else {
            w.put(&[0x21])?;
            return w.put(&count);
        };
        let bytes = if is_first { first } else { rest };
        let sort = 0x12 | u8::from(*wide_text) << 2 | u8::from(*font != 0);
        w.put(&[sort])?;
        if *font != 0 {
            w.put(&[*font])?;
        }
        w.put(&count)?;
        w.copy(at.saturating_add(wide(bytes.start)), wide(bytes.len()))
    };
    let copy = |w: &mut Writer<'_>, bytes: Range<usize>| {
        w.copy(at.saturating_add(wide(bytes.start)), wide(bytes.len()))
    };
    copy(w, PACKAGE..block.start)?;
    part(w, found.before, true)?;
    add(w, text, new)?;
    part(w, found.after, false)?;
    copy(w, block.end..end)?;
    w.put(&[0]).map(|()| true)
}

/// `SetString`.
extern "efiapi" fn set(
    _this: Address,
    handle: hii::List,
    number: u16,
    language: Address,
    text: Address,
    font: Address,
) -> Status {
    serve(|s| {
        let wanted = Language::read(&s.reach, language)?;
        let text = Wide::read(&s.reach, text)?;
        if number == 0 {
            return Err(Status::INVALID_PARAMETER);
        }
        let list = s.packages.list(handle)?;
        let has = |package: &[u8]| packages::named(package, number).is_some();
        let found = all(s, &list)?.find(|(_, p)| is_for(p, &wanted) && has(p));
        let home = found.ok_or(Status::NOT_FOUND)?.0.start;
        let font = Font::read(s, font)?;
        let block = build(s, list.at, |w| {
            again(w, &list, |w, range, at| {
                if range.start == home {
                    exchange(w, at, wide(range.len()), number, text, font)
                } else {
                    Ok(false)
                }
            })
        })?;
        replace(s, handle, block)
    })
}

/// `GetLanguages`: the languages of each package, all with semicolons between them.
extern "efiapi" fn languages(
    _this: Address,
    handle: hii::List,
    buffer: Address,
    size: Address,
) -> Status {
    serve(|s| {
        let room: u64 = s.reach.load(size)?;
        if room != 0 && buffer == 0 {
            return Err(Status::INVALID_PARAMETER);
        }
        let list = s.packages.list(handle)?;
        let mut needed: u64 = 0;
        for (_, package) in all(s, &list)? {
            let language = languages_of(package);
            needed = needed
                .saturating_add(wide(language.len()))
                .saturating_add(1);
        }
        if needed == 0 {
            return Err(Status::NOT_FOUND);
        }
        fits(s, size, needed, buffer)?;
        let mut to = buffer;
        let mut place = LIST;
        while let Some(found) = packages::next(s.reach.bytes(list.at, list.size)?, place) {
            place = found.range.end;
            if found.kind != kind::STRINGS {
                continue;
            }
            let at = list.at.saturating_add(wide(found.range.start));
            let package = s.reach.bytes(at, wide(found.range.len()))?;
            let length = wide(languages_of(package).len());
            if to != buffer {
                s.reach.store(to.saturating_sub(1), b';')?;
            }
            s.reach
                .copy(at.saturating_add(wide(LANGUAGES)), to, length)?;
            to = to.saturating_add(length);
            s.reach.store(to, 0_u8)?;
            to = to.saturating_add(1);
        }
        Ok(())
    })
}

/// `GetSecondaryLanguages`: the languages after the first one of a package. As in EDK II, a
/// package without them gives the same status as a language that no package has.
extern "efiapi" fn secondary(
    _this: Address,
    handle: hii::List,
    primary: Address,
    buffer: Address,
    size: Address,
) -> Status {
    serve(|s| {
        let wanted = Language::read(&s.reach, primary)?;
        let room: u64 = s.reach.load(size)?;
        if room != 0 && buffer == 0 {
            return Err(Status::INVALID_PARAMETER);
        }
        let list = s.packages.list(handle)?;
        let found = all(s, &list)?.find(|(_, package)| is_for(package, &wanted));
        let (range, package) = found.ok_or(Status::INVALID_LANGUAGE)?;
        let all = packages::strings(package).ok_or(Status::INVALID_LANGUAGE)?;
        let first = all.language.len().saturating_add(1);
        let rest = all.languages.get(first..).ok_or(Status::INVALID_LANGUAGE)?;
        // The 0 at the end goes with them.
        let needed = wide(rest.len()).saturating_add(1);
        let from = LANGUAGES.saturating_add(first).saturating_add(range.start);
        fits(s, size, needed, buffer)?;
        let from = list.at.saturating_add(wide(from));
        s.reach.copy(from, buffer, needed)
    })
}
