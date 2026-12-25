// SPDX-License-Identifier: MIT
//! The HII database, and the strings in it.

use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

use lean_boot_uefi::hii::{DATABASE, Database, STRING, Strings, news};
use lean_boot_uefi::{Address, Guid, Status, groups, protocols};

use crate::devices::{handles, protocol, text};
use crate::guest::{NOWHERE, at, call, conclude, handle, read, same, write};
use crate::handles::{install, uninstall};
use crate::images::free;

const DONE: Status = Status::SUCCESS;
const BAD: Status = Status::INVALID_PARAMETER;
const MISSING: Status = Status::NOT_FOUND;
const SMALL: Status = Status::BUFFER_TOO_SMALL;
/// A list that there never was.
const NONE: u64 = 0x1234_5678;
/// The GUIDs of two lists, of a package, and of two keyboard layouts.
const FIRST: Guid = Guid([1; 16]);
const SECOND: Guid = Guid([2; 16]);
const OWN: Guid = Guid([3; 16]);
const KEYS: [Guid; 2] = [Guid([4; 16]), Guid([5; 16])];

/// Bytes that are put together.
struct Bytes {
    all: [u8; 1024],
    length: usize,
}

impl Bytes {
    fn put(&mut self, bytes: &[u8]) -> &mut Self {
        self.all[self.length..][..bytes.len()].copy_from_slice(bytes);
        self.length += bytes.len();
        self
    }

    /// The start of a list.
    fn list(guid: Guid) -> Self {
        let mut new = Self {
            all: [0; 1024],
            length: 0,
        };
        new.put(&guid.0).put(&[0; 4]);
        new
    }

    fn package(&mut self, kind: u8, content: &[u8]) -> &mut Self {
        let [a, b, ..] = (content.len() + 4).to_le_bytes();
        self.put(&[a, b, 0, kind]).put(content)
    }

    /// A package of strings.
    fn strings(&mut self, language: &str, blocks: &[u8]) -> &mut Self {
        let offset = 47 + language.len();
        let [a, b, ..] = (offset + blocks.len()).to_le_bytes();
        self.put(&[a, b, 0, 4]);
        self.put(&[offset as u8, 0, 0, 0, offset as u8, 0, 0, 0]);
        self.put(&[0; 32]).put(&[1, 0]);
        self.put(language.as_bytes()).put(&[0]).put(blocks)
    }

    /// The end of a list, and the address of all of it.
    fn end(&mut self) -> Address {
        self.package(0xdf, &[]);
        let length = self.length as u32;
        self.all[16..20].copy_from_slice(&length.to_le_bytes());
        at(self.all.as_ptr())
    }

    fn get(&self) -> &[u8] {
        &self.all[..self.length]
    }
}

/// Calls a function of the database.
macro_rules! data {
    ($name:ident($($argument:expr),* $(,)?)) => {{
        let (this, _) = found();
        // SAFETY: a good call is as UEFI has it, and a bad one is what the test is about.
        unsafe { (read::<Database>(this).$name)(this $(, $argument)*) }
    }};
}

/// Calls a function for strings.
macro_rules! string {
    ($name:ident($($argument:expr),* $(,)?)) => {{
        let (_, this) = found();
        // SAFETY: as for the database.
        unsafe { (read::<Strings>(this).$name)(this $(, $argument)*) }
    }};
}

/// The two protocols.
fn found() -> (Address, Address) {
    let (found, _) = handles(&DATABASE);
    (protocol(found[0], &DATABASE), protocol(found[0], &STRING))
}

fn new(list: Address, driver: u64) -> (Status, u64) {
    let mut handle = 0;
    (data!(new(list, driver, at(&raw mut handle))), handle)
}

/// Exports a list, or all.
fn export(list: u64) -> (Status, Bytes) {
    let mut to = Bytes::list(FIRST);
    let mut size = to.all.len() as u64;
    let place = at(to.all.as_mut_ptr());
    let status = data!(export(list, at(&raw mut size), place));
    to.length = size as usize;
    (status, to)
}

fn lists(kind: u8, guid: Address) -> (Status, u64, [u64; 4]) {
    let (mut size, mut lists) = (32_u64, [0; 4]);
    let place = at(lists.as_mut_ptr());
    let status = data!(lists(kind, guid, at(&raw mut size), place));
    (status, size, lists)
}

/// What a function has heard: how many calls, and what the last one was.
static CALLS: AtomicU64 = AtomicU64::new(0);
static LAST: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
/// The list that the function removes when it is called, if any.
static REMOVES: AtomicU64 = AtomicU64::new(0);
/// Not 0 if it writes over the start of the package when it is called.
static SPOILS: AtomicU64 = AtomicU64::new(0);

unsafe extern "efiapi" fn hears(
    kind: u8,
    guid: Address,
    package: Address,
    list: u64,
    news: u64,
) -> Status {
    CALLS.fetch_add(1, Relaxed);
    let header: u32 = read(package);
    let own = guid == 0 || (guid == package + 4 && read::<Guid>(guid) == OWN);
    let good = header >> 24 == u32::from(kind) && own;
    for (to, value) in LAST.iter().zip([kind.into(), list, news, good.into()]) {
        to.store(value, Relaxed);
    }
    let removes = REMOVES.swap(0, Relaxed);
    if removes != 0 {
        same!(data!(remove(removes)), DONE);
    }
    if SPOILS.swap(0, Relaxed) != 0 {
        write(package, u32::MAX);
    }
    DONE
}

/// What was heard since the last question.
fn heard() -> (u64, [u64; 4]) {
    let last = [0, 1, 2, 3].map(|i| LAST[i].swap(0, Relaxed));
    (CALLS.swap(0, Relaxed), last)
}

fn register(kind: u8, guid: Address, news: u64) -> (Status, u64) {
    let mut handle = 0;
    let function = at(hears as *const ());
    let status = data!(register(kind, guid, function, news, at(&raw mut handle)));
    (status, handle)
}

pub(crate) fn test() -> Status {
    let before = free();
    let (all, count) = handles(&STRING);
    same!((count, all), (1, handles(&DATABASE).0));
    database();
    changes();
    one_of_two();
    getting();
    setting();
    fonts();
    damaged();
    same!(lists(0, 0).0, MISSING);
    same!(free(), before);
    keyboard();
    conclude("packages and strings")
}

fn database() {
    let mut one = Bytes::list(FIRST);
    one.package(1, &[&OWN.0[..], b"data"].concat_in::<20>());
    one.package(2, b"form").strings("en", b"\x10a\0\0");
    let mut two = Bytes::list(SECOND);
    let two = two.package(2, b"other").end();
    let list = one.end();
    same!(lists(0, 0).0, MISSING);
    same!(export(0).0, MISSING);

    let (status, first) = new(list, handle());
    same!(status, DONE);
    // The same again, but for another program too.
    same!(new(list, handle()).0, BAD);
    let (status, second) = new(list, 0);
    same!((status, second != first), (DONE, true));
    let (status, third) = new(two, handle());
    same!(status, DONE);
    let mut driver = 0;
    same!(data!(driver(first, at(&raw mut driver))), DONE);
    same!(driver, handle());
    same!(data!(driver(NONE, at(&raw mut driver))), BAD);
    same!(data!(driver(first, 0)), BAD);
    for (list, driver, place) in [(0, 0, 1), (NOWHERE, 0, 1), (list, 0, 0)] {
        let mut handle = 0;
        let place = if place == 0 { 0 } else { at(&raw mut handle) };
        same!(data!(new(list, driver, place)), BAD);
    }

    same!(lists(0, 0), (DONE, 24, [first, second, third, 0]));
    same!(lists(4, 0), (DONE, 16, [first, second, 0, 0]));
    same!(lists(1, at(&OWN)), (DONE, 16, [first, second, 0, 0]));
    same!(lists(1, at(&FIRST)).0, MISSING);
    same!(lists(1, 0).0, BAD);
    same!(lists(4, at(&OWN)).0, BAD);
    same!(lists(9, 0).0, MISSING);
    let mut size = 0_u64;
    same!(data!(lists(0, 0, at(&raw mut size), 0)), SMALL);
    same!(size, 24);
    same!(data!(lists(0, 0, at(&raw mut size), 0)), BAD);
    same!(data!(lists(0, 0, 0, 0)), BAD);

    let (status, back) = export(first);
    same!((status, back.get() == one.get()), (DONE, true));
    let (status, back) = export(0);
    same!((status, back.length), (DONE, 2 * one.length + 33));
    same!(back.get()[one.length..].starts_with(one.get()), true);
    same!(export(NONE).0, MISSING);
    let mut size = one.length as u64 - 1;
    let mut to = [0_u8; 256];
    let place = at(to.as_mut_ptr());
    same!(data!(export(first, at(&raw mut size), place)), SMALL);
    same!((size, to), (one.length as u64, [0; 256]));
    same!(data!(export(first, at(&raw mut size), 0)), BAD);

    same!(data!(remove(NONE)), MISSING);
    for list in [first, second, third] {
        same!(data!(remove(list)), DONE);
        same!(data!(remove(list)), MISSING);
    }

    // The list of a program with a device path gets the path, and not one of its own.
    let path = [1_u8, 1, 6, 0, 9, 9, 0x7f, 0xff, 4, 0];
    let (_, with_path) = install(0, &protocols::DEVICE_PATH, at(&path));
    let mut one = Bytes::list(FIRST);
    let one = one.package(8, b"mine").package(2, b"form").end();
    let (status, list) = new(one, with_path);
    same!(status, DONE);
    let mut wanted = Bytes::list(FIRST);
    wanted.package(2, b"form").package(8, &path).end();
    same!(export(list).1.get() == wanted.get(), true);
    same!(data!(remove(list)), DONE);
    same!(
        uninstall(with_path, &protocols::DEVICE_PATH, at(&path)),
        DONE
    );
}

/// Parts of an array, one after the other.
trait ConcatIn {
    fn concat_in<const N: usize>(&self) -> [u8; N];
}
impl<const M: usize> ConcatIn for [&[u8]; M] {
    fn concat_in<const N: usize>(&self) -> [u8; N] {
        let mut all = [0; N];
        let bytes = self.iter().flat_map(|part| part.iter());
        all.iter_mut().zip(bytes).for_each(|(to, from)| *to = *from);
        all
    }
}

/// An update of one of two packages that each have a GUID.
fn one_of_two() {
    let of = |guid: Guid, words: &[u8; 4]| [&guid.0[..], words].concat_in::<20>();
    let (own, other) = (of(OWN, b"data"), of(KEYS[0], b"else"));
    let mut old = Bytes::list(FIRST);
    let old = old.package(1, &own).package(1, &other).end();
    let mut update = Bytes::list(SECOND);
    let update = update.package(1, &of(KEYS[0], b"more")).end();
    let mut wanted = Bytes::list(FIRST);
    wanted
        .package(1, &own)
        .package(1, &of(KEYS[0], b"more"))
        .end();
    let (_, list) = new(old, 0);
    let (_, listener) = register(1, at(&OWN), news::REMOVE);
    heard();
    same!(data!(update(list, update)), DONE);
    // The one with the other GUID stays, and nobody hears that it went.
    same!(heard().0, 0);
    let (status, back) = export(list);
    same!((status, back.get() == wanted.get()), (DONE, true));
    same!(data!(remove(list)), DONE);
    same!(heard(), (1, [1, list, news::REMOVE, 1]));
    same!(data!(unregister(listener)), DONE);
}

/// Updates, and the functions that hear of them.
fn changes() {
    let mut old = Bytes::list(FIRST);
    let content = [&OWN.0[..], b"data"].concat_in::<20>();
    let old = old
        .package(1, &content)
        .package(2, b"form")
        .strings("en", b"\x10a\0\0")
        .end();
    let mut update = Bytes::list(SECOND);
    let update = update.package(2, b"new").package(2, b"newer").end();
    let mut wanted = Bytes::list(FIRST);
    wanted
        .package(1, &content)
        .strings("en", b"\x10a\0\0")
        .package(2, b"new")
        .package(2, b"newer")
        .end();

    let mut place = 0_u64;
    same!(register(1, 0, 1).0, BAD);
    same!(register(2, at(&OWN), 1).0, BAD);
    same!(register(2, 0, 3).0, BAD);
    same!(data!(register(2, 0, NOWHERE, 1, at(&raw mut place))), BAD);
    same!(data!(register(2, 0, at(hears as *const ()), 1, 0)), BAD);
    let mut handles = [0; 5];
    let own = at(&OWN);
    let asks = [
        (1, own, news::NEW),
        (2, 0, news::REMOVE),
        (2, 0, news::ADD),
        (1, own, news::EXPORT),
        (4, 0, news::NEW),
    ];
    for (to, (kind, guid, news)) in handles.iter_mut().zip(asks) {
        let (status, handle) = register(kind, guid, news);
        same!(status, DONE);
        *to = handle;
    }
    same!(heard().0, 0);
    let (status, list) = new(old, 0);
    same!(status, DONE);
    same!(heard(), (2, [4, list, news::NEW, 1]));
    same!(data!(update(list, update)), DONE);
    // One package went, and two came.
    same!(heard(), (3, [2, list, news::ADD, 1]));
    let mut size = 0_u64;
    same!(data!(export(list, at(&raw mut size), 0)), SMALL);
    same!(heard().0, 0);
    let (status, back) = export(list);
    same!((status, back.get() == wanted.get()), (DONE, true));
    same!(heard(), (1, [1, list, news::EXPORT, 1]));
    same!(data!(update(list, 0)), BAD);
    same!(data!(update(NONE, update)), MISSING);

    // A function that takes the list away while it changes.
    REMOVES.store(list, Relaxed);
    same!(data!(update(list, update)), Status::ABORTED);
    same!(data!(remove(list)), MISSING);
    heard();
    for handle in handles {
        same!(data!(unregister(handle)), DONE);
        same!(data!(unregister(handle)), MISSING);
    }
    let (_, list) = new(old, 0);
    same!(data!(remove(list)), DONE);
    same!(heard().0, 0);
}

/// A keyboard layout with this many bytes.
fn layout(guid: Guid, size: u8) -> [u8; 30] {
    let mut layout = [size; 30];
    layout[1] = 0;
    layout[2..18].copy_from_slice(&guid.0);
    layout
}

fn get_layout(guid: Address, room: u16) -> (Status, u16, [u8; 30]) {
    let (mut size, mut data) = (room, [0; 30]);
    let place = at(data.as_mut_ptr());
    let status = data!(get_layout(guid, at(&raw mut size), place));
    (status, size, data)
}

fn keyboard() {
    let (one, two) = (layout(KEYS[0], 30), layout(KEYS[1], 30));
    let mut list = Bytes::list(FIRST);
    let list = list
        .package(9, &[&[2, 0][..], &one, &two].concat_in::<62>())
        .end();
    let mut size = 0_u16;
    let mut found = [FIRST; 2];
    let place = at(found.as_mut_ptr());
    same!(data!(layouts(at(&raw mut size), 0)), MISSING);
    same!(data!(set_layout(at(&KEYS[0]))), MISSING);
    let (status, handle) = new(list, 0);
    same!(status, DONE);
    same!(data!(layouts(at(&raw mut size), 0)), SMALL);
    same!(size, 32);
    same!(data!(layouts(at(&raw mut size), 0)), BAD);
    same!(data!(layouts(at(&raw mut size), place)), DONE);
    same!((size, found), (32, KEYS));

    same!(get_layout(at(&KEYS[1]), 30), (DONE, 30, two));
    same!(get_layout(at(&KEYS[1]), 29), (SMALL, 30, [0; 30]));
    same!(get_layout(at(&FIRST), 30).0, MISSING);
    same!(get_layout(0, 30).0, MISSING);
    let mut event = 0;
    let group = at(&groups::KEYBOARD_LAYOUT);
    let status = call!(create_event_ex(0, 0, 0, 0, group, at(&raw mut event)));
    same!(status, DONE);
    let signaled = || call!(check_event(event));
    same!(data!(set_layout(at(&KEYS[1]))), DONE);
    same!(signaled(), DONE);
    same!(data!(set_layout(at(&KEYS[1]))), DONE);
    same!(signaled(), Status::NOT_READY);
    same!(data!(set_layout(0)), BAD);
    // It stays when its list goes.
    same!(data!(remove(handle)), DONE);
    same!(get_layout(0, 30), (DONE, 30, two));
    same!(call!(close_event(event)), DONE);
}

/// Reads a string. Gives its size, its characters, and its font.
fn get(list: u64, language: &[u8], number: u16) -> (Status, u64, [u16; 8], Address) {
    let (mut size, mut units, mut font) = (16_u64, [0; 8], 0);
    let status = string!(get(
        at(language.as_ptr()),
        list,
        number,
        at(units.as_mut_ptr()),
        at(&raw mut size),
        at(&raw mut font),
    ));
    (status, size, units, font)
}

fn is(list: u64, language: &[u8], number: u16, wanted: &str) -> bool {
    let (status, size, units, font) = get(list, language, number);
    if font != 0 {
        same!(call!(free_pool(font)), DONE);
    }
    let length = wanted.encode_utf16().count() as u64 * 2 + 2;
    (status, size, units) == (DONE, length, text::<8>(wanted))
}

fn getting() {
    let mut list = Bytes::list(FIRST);
    let list = list
        .strings(
            "en-US;en-GB;x",
            b"\x10one\0\x14\xe9\0\0\0\x20\x01\0\x22\x01\x12\x02\0a\0b\0\0",
        )
        .strings("fr", b"\x10un\0\x21\x04\0\x10six\0\0")
        .end();
    let (status, list) = new(list, 0);
    same!(status, DONE);
    for (number, wanted) in [(1, "one"), (2, "\u{e9}"), (3, "one"), (5, "a"), (6, "b")] {
        same!(is(list, b"en-US\0", number, wanted), true);
    }
    same!(is(list, b"EN-us\0", 1, "one"), true);
    same!(is(list, b"fr\0", 6, "six"), true);
    let nobody = Status::INVALID_LANGUAGE;
    same!(get(list, b"fr\0", 5).0, nobody);
    same!(get(list, b"en-GB\0", 1).0, nobody);
    same!(get(list, b"fr\0", 4).0, MISSING);
    same!(get(list, b"fr\0", 7).0, MISSING);
    same!(get(list, b"fr\0", 0).0, BAD);
    same!(get(NONE, b"fr\0", 1).0, MISSING);
    let (language, mut size) = (at(c"fr".as_ptr()), 4_u64);
    let mut units = [7_u16; 4];
    let (place, size_place) = (at(units.as_mut_ptr()), at(&raw mut size));
    same!(string!(get(language, list, 1, place, size_place, 0)), SMALL);
    same!((size, units), (6, [7; 4]));
    same!(string!(get(language, list, 1, 0, size_place, 0)), BAD);
    same!(string!(get(0, list, 1, place, size_place, 0)), BAD);
    same!(string!(get(language, list, 1, place, 0, 0)), BAD);

    let (mut size, mut names) = (0_u64, [0_u8; 17]);
    let (place, size_place) = (at(names.as_mut_ptr()), at(&raw mut size));
    same!(string!(languages(list, 0, size_place)), SMALL);
    same!(string!(languages(list, 0, size_place)), BAD);
    same!(string!(languages(list, place, size_place)), DONE);
    same!((size, &names), (17, b"en-US;en-GB;x;fr\0"));
    same!(string!(languages(NONE, place, size_place)), MISSING);
    let mut names = [0_u8; 8];
    let place = at(names.as_mut_ptr());
    size = 7;
    let other =
        |language: &[u8]| string!(secondary(list, at(language.as_ptr()), place, size_place));
    same!(other(b"en-US\0"), SMALL);
    same!(other(b"en-US\0"), DONE);
    same!(other(b"fr\0"), nobody);
    same!(other(b"de\0"), nobody);
    same!((size, &names), (8, b"en-GB;x\0"));
    same!(data!(remove(list)), DONE);
}

fn new_string(list: u64, language: &[u8], name: &str, words: &str, font: Address) -> (Status, u16) {
    let (mut number, name_units, words) = (0, text::<16>(name), text::<16>(words));
    let name = if name.is_empty() { 0 } else { at(&name_units) };
    let place = at(&raw mut number);
    let language = at(language.as_ptr());
    let status = string!(new(list, place, language, name, at(&words), font));
    (status, number)
}

fn set_string(list: u64, language: &[u8], number: u16, words: &str, font: Address) -> Status {
    let words = text::<16>(words);
    string!(set(list, number, at(language.as_ptr()), at(&words), font))
}

fn setting() {
    let mut empty = Bytes::list(FIRST);
    let (_, list) = new(empty.package(2, b"form").end(), 0);
    let (_, listener) = register(4, 0, news::NEW);
    let (mut size, mut names) = (8_u64, [0_u8; 8]);
    let place = at(names.as_mut_ptr());
    same!(string!(languages(list, place, at(&raw mut size))), MISSING);
    same!(new_string(list, b"en\0", "", "two", 0).0, BAD);
    same!(new_string(NONE, b"en\0", "English", "two", 0).0, MISSING);
    same!(new_string(list, b"en\0", "English", "two", 0), (DONE, 2));
    same!(heard(), (1, [4, list, news::NEW, 1]));
    same!(is(list, b"en\0", 1, "English"), true);
    same!(is(list, b"en\0", 2, "two"), true);
    // It is empty in the other languages, until it is set there.
    same!(new_string(list, b"de\0", "Deutsch", "drei", 0), (DONE, 3));
    same!(is(list, b"en\0", 3, ""), true);
    same!(is(list, b"de\0", 2, ""), true);
    same!(is(list, b"de\0", 3, "drei"), true);
    same!(heard().0, 1);
    same!(new_string(list, b"en\0", "", "four", 0), (DONE, 4));
    same!(heard().0, 0);
    same!(set_string(list, b"en\0", 3, "three", 0), DONE);
    same!(set_string(list, b"de\0", 2, "zwei", 0), DONE);
    same!(set_string(list, b"de\0", 4, "vier", 0), DONE);
    let german = ["Deutsch", "zwei", "drei", "vier"];
    let english = ["English", "two", "three", "four"];
    for (language, words) in [(b"de\0", german), (b"en\0", english)] {
        for (number, wanted) in (1..).zip(words) {
            same!(is(list, language, number, wanted), true);
        }
    }
    same!(set_string(list, b"en\0", 5, "x", 0), MISSING);
    same!(set_string(list, b"en\0", 0, "x", 0), BAD);
    same!(set_string(list, b"fr\0", 1, "x", 0), MISSING);
    same!(string!(set(list, 1, at(b"en\0"), 0, 0)), BAD);
    same!(data!(unregister(listener)), DONE);
    same!(data!(remove(list)), DONE);

    // Strings in the middle of blocks of every sort.
    let blocks = b"\x12\x03\0a\0b\0c\0\x21\x03\0\x20\x02\0\x16\x02\0d\0\0\0e\0\0\0\0";
    let mut list = Bytes::list(FIRST);
    let (_, list) = new(list.strings("en", blocks).package(2, b"form").end(), 0);
    for (number, new) in [
        (2, "B"),
        (5, "gap"),
        (7, "own"),
        (9, ""),
        (1, "long"),
        (8, "D"),
    ] {
        same!(set_string(list, b"en\0", number, new, 0), DONE);
    }
    let wanted = ["long", "B", "c", "", "gap", "", "own", "D", ""];
    for (number, wanted) in (1..).zip(wanted) {
        if number == 4 || number == 6 {
            same!(get(list, b"en\0", number).0, MISSING);
        } else {
            same!(is(list, b"en\0", number, wanted), true);
        }
    }
    same!(new_string(list, b"en\0", "", "ten", 0), (DONE, 10));
    same!(is(list, b"en\0", 10, "ten"), true);
    same!(lists(2, 0).0, DONE);
    same!(data!(remove(list)), DONE);
}

/// Fonts: an `EFI_FONT_INFO` is a style of four bytes, a size of two, and a name.
fn fonts() {
    let known = *b"\x01\0\0\0\x0c\0F\0\0\0";
    let unknown = *b"\x02\0\0\0\x0c\0F\0\0\0";
    let packaged = *b"\x05\0\0\0\x10\0G\0\0\0";
    let (known, unknown, packaged) = (at(&known), at(&unknown), at(&packaged));
    let mut list = Bytes::list(FIRST);
    let list = list
        .strings(
            "en",
            b"\x31\x40\x0f\0\x07\x0c\0\x01\0\0\0F\0\0\0\x11\x07one\0\x10two\0\0",
        )
        .package(
            5,
            b"\0\0\0\0\0\0\0\0\x08\0\x10\0\0\0\0\0\0\0\x05\0\0\0G\0\0\0",
        )
        .end();
    let (status, list) = new(list, 0);
    same!(status, DONE);
    let font = |number| {
        let (status, _, _, font) = get(list, b"en\0", number);
        let bytes = if font == 0 { [0; 10] } else { read(font) };
        if font != 0 {
            same!(call!(free_pool(font)), DONE);
        }
        (status, bytes)
    };
    let bytes = |at| (DONE, read::<[u8; 10]>(at));
    same!(font(1), bytes(known));
    same!(font(2), (DONE, [0; 10]));
    same!(new_string(list, b"en\0", "", "x", unknown).0, BAD);
    same!(set_string(list, b"en\0", 2, "x", unknown), BAD);
    same!(new_string(list, b"en\0", "", "three", known), (DONE, 3));
    same!(new_string(list, b"en\0", "", "four", packaged), (DONE, 4));
    same!(new_string(list, b"de\0", "D", "five", packaged), (DONE, 5));
    // Without a font, a string that is set keeps its own.
    same!(set_string(list, b"en\0", 1, "ONE", 0), DONE);
    same!(set_string(list, b"en\0", 2, "TWO", packaged), DONE);
    let wanted = [(1, known), (2, packaged), (3, known), (4, packaged)];
    for (number, at) in wanted {
        same!(font(number), bytes(at));
    }
    for (number, words) in (1..).zip(["ONE", "TWO", "three", "four", ""]) {
        same!(is(list, b"en\0", number, words), true);
    }
    same!(is(list, b"de\0", 5, "five"), true);
    same!(data!(remove(list)), DONE);
}

/// Lists that make no sense, and one that the program writes to after it gave it away.
fn damaged() {
    let mut good = Bytes::list(FIRST);
    good.strings(
        "en",
        b"\x10one\0\x31\x40\x0f\0\x07\x0c\0\x01\0\0\0F\0\0\0\0",
    )
    .package(9, &[&[1, 0][..], &layout(KEYS[0], 30)].concat_in::<32>())
    .end();
    let list = at(good.all.as_mut_ptr());
    let (status, handle) = new(list, 0);
    same!((status, data!(remove(handle))), (DONE, DONE));
    let mut taken = 0;
    for i in 16..good.length {
        for value in [0_u8, 0xff, 0x7f] {
            let old = good.all[i];
            write(list + i as u64, value);
            let (status, handle) = new(list, 0);
            if status == DONE {
                taken += 1;
                let (_, _, _, font) = get(handle, b"en\0", 1);
                if font != 0 {
                    same!(call!(free_pool(font)), DONE);
                }
                let _ = get_layout(at(&KEYS[0]), 30).0;
                let _ = new_string(handle, b"en\0", "", "x", 0);
                let _ = data!(remove(handle));
            }
            write(list + i as u64, old);
        }
    }
    // Most bytes are the content of something, which can be anything.
    same!(taken > 100, true);
    let mut wrong = Bytes::list(FIRST);
    wrong.strings("en", b"\x99\0").end();
    same!(new(at(wrong.all.as_ptr()), 0).0, BAD);
    // A length that goes past the end of memory.
    let mut huge = Bytes::list(FIRST);
    huge.end();
    write(at(huge.all.as_ptr()) + 16, u32::MAX);
    same!(new(at(huge.all.as_ptr()), 0).0, BAD);

    // A function learns where the package is in the database, and changes it there.
    let (status, listener) = register(4, 0, news::NEW);
    same!(status, DONE);
    SPOILS.store(1, Relaxed);
    let (status, handle) = new(list, 0);
    same!((status, heard().0), (DONE, 1));
    same!(get(handle, b"en\0", 1).0, MISSING);
    same!(lists(4, 0).0, MISSING);
    same!(get_layout(at(&KEYS[0]), 30).0, MISSING);
    same!(new_string(handle, b"en\0", "", "x", 0).0, BAD);
    same!(export(handle).1.length, good.length);
    same!(data!(remove(handle)), DONE);
    same!(data!(unregister(listener)), DONE);
}
