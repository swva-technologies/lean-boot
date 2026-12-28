// SPDX-License-Identifier: MIT
//! Variables and the time, while boot services run.

use lean_boot_uefi::files::Time;
use lean_boot_uefi::{Address, Guid, Status};

use crate::devices::text;
use crate::guest::{NOWHERE, at, call, conclude, run, same};
use crate::memory::pool;
use crate::secure;

/// Whose the variables are that UEFI gives a meaning.
pub(crate) const GLOBAL: Guid = Guid::new(
    0x8be4_df61,
    0x93ca,
    0x11d2,
    [0xaa, 0x0d, 0x00, 0xe0, 0x98, 0x03, 0x2b, 0x8c],
);
/// Whose the variables of the tests are.
pub(crate) const OURS: Guid = Guid::new(1, 2, 3, [4; 8]);
/// They can be seen while boot services run.
pub(crate) const BOOT: u32 = 2;
/// And after that too.
pub(crate) const BOTH: u32 = 6;
/// And after a restart, if there is a disk for them.
pub(crate) const LASTS: u32 = 7;
const APPEND: u32 = 0x40;
const BAD: Status = Status::INVALID_PARAMETER;
const DONE: Status = Status::SUCCESS;
const MISSING: Status = Status::NOT_FOUND;

/// Sets a variable.
pub(crate) fn set(name: &str, vendor: &Guid, attributes: u32, data: &[u8]) -> Status {
    let (name, size) = (text::<64>(name), data.len() as u64);
    run!(set_variable(
        at(&name),
        at(vendor),
        attributes,
        size,
        at(data.as_ptr())
    ))
}

/// Reads a variable into a buffer of so many bytes. Gives its attributes, its size and the
/// buffer.
pub(crate) fn get<const N: usize>(name: &str, vendor: &Guid) -> (Status, u32, u64, [u8; N]) {
    let (mut attributes, mut size, mut data) = (0, N as u64, [0; N]);
    let status = run!(get_variable(
        at(&text::<64>(name)),
        at(vendor),
        at(&raw mut attributes),
        at(&raw mut size),
        at(data.as_mut_ptr()),
    ));
    (status, attributes, size, data)
}

/// Goes through all variables, and gives how many there are, and how many of them are ours.
pub(crate) fn walk() -> (u32, u32) {
    let (mut name, mut vendor) = ([0_u16; 64], Guid([0; 16]));
    let (mut all, mut ours) = (0, 0);
    loop {
        let mut size = 128_u64;
        let place = at(name.as_mut_ptr());
        let status = run!(get_next_variable_name(
            at(&raw mut size),
            place,
            at(&raw mut vendor)
        ));
        if status != DONE || all == 1000 {
            same!(status, MISSING);
            return (all, ours);
        }
        let units = name.iter().position(|unit| *unit == 0).unwrap_or(0);
        same!(size, 2 * units as u64 + 2);
        all += 1;
        ours += u32::from(vendor == OURS);
    }
}

/// How much there can be, how much is left, and how much one variable can have.
fn space(attributes: u32) -> (Status, [u64; 3]) {
    let mut places = [0; 3];
    let start: Address = at(places.as_mut_ptr());
    let status = run!(query_variable_info(
        attributes,
        start,
        start + 8,
        start + 16
    ));
    (status, places)
}

pub(crate) fn test() -> Status {
    good();
    refused();
    full();
    time();
    conclude("variables and the time")
}

fn good() {
    let before = walk();
    same!(before.1, 0);
    same!(set("Test", &OURS, BOOT, b"abc"), DONE);
    same!(get::<4>("Test", &OURS), (DONE, BOOT, 3, *b"abc\0"));
    // The same name of somebody else is another variable.
    same!(get::<4>("Test", &GLOBAL).0, MISSING);
    same!(get::<4>("Tes", &OURS).0, MISSING);
    same!(set("Test", &OURS, BOOT | APPEND, b"def"), DONE);
    same!(get::<6>("Test", &OURS), (DONE, BOOT, 6, *b"abcdef"));
    // Too little room: the size and the attributes are told, and nothing else.
    let small = Status::BUFFER_TOO_SMALL;
    same!(get::<5>("Test", &OURS), (small, BOOT, 6, [0; 5]));
    // Nothing more, which changes nothing and is no error.
    same!(set("Test", &OURS, BOOT | APPEND, b""), DONE);
    same!(set("Test", &OURS, BOTH, b"x"), BAD);
    same!(get::<6>("Test", &OURS), (DONE, BOOT, 6, *b"abcdef"));
    same!(set("Other", &OURS, BOTH | 1, b"x"), DONE);
    same!(get::<1>("Other", &OURS), (DONE, BOTH | 1, 1, *b"x"));
    same!(walk(), (before.0 + 2, 2));
    // Without bytes, or without attributes, it goes away.
    same!(set("Test", &OURS, BOOT, b""), DONE);
    same!(set("Other", &OURS, 0, b"abc"), DONE);
    same!(set("Other", &OURS, BOOT, b""), MISSING);
    same!(walk(), before);
}

fn refused() {
    let name = text::<8>("Test");
    let (vendor, data) = (at(&OURS), at(b"abc"));
    let set_raw = |name, vendor, attributes, size, data| {
        run!(set_variable(name, vendor, attributes, size, data))
    };
    for (name, vendor, attributes, size, data, said) in [
        (0, vendor, BOOT, 3, data, BAD),
        (at(&name), 0, BOOT, 3, data, BAD),
        (NOWHERE, vendor, BOOT, 3, data, BAD),
        (at(&name), NOWHERE, BOOT, 3, data, BAD),
        (at(&name), vendor, BOOT, 3, NOWHERE, BAD),
        (at(&name), vendor, BOOT, u64::MAX, data, BAD),
        // The empty name.
        (at(&name) + 8, vendor, BOOT, 3, data, BAD),
        // Attributes that need others, that nobody knows, and those of kinds that are not here.
        (at(&name), vendor, 4, 3, data, BAD),
        (at(&name), vendor, APPEND, 3, data, BAD),
        (at(&name), vendor, BOOT | 0x100, 3, data, BAD),
        (at(&name), vendor, BOOT | 0x20, 3, data, Status::UNSUPPORTED),
        (at(&name), vendor, BOTH | 8, 3, data, Status::UNSUPPORTED),
        (at(&name), vendor, 0, 0, 0, MISSING),
    ] {
        same!(set_raw(name, vendor, attributes, size, data), said);
    }
    // The firmware's own.
    secure::protected();
    same!(get::<1>("SecureBoot", &GLOBAL).0, MISSING);
    for name in ["BootCurrent", "OsIndicationsSupported"] {
        same!(set(name, &GLOBAL, BOTH, b"xx"), Status::WRITE_PROTECTED);
    }
    same!(
        get::<8>("OsIndicationsSupported", &GLOBAL),
        (DONE, BOTH, 8, [0; 8])
    );

    same!(set("Test", &OURS, BOOT, b"abc"), DONE);
    let (mut size, mut place) = (8_u64, [0_u8; 8]);
    let (sized, placed) = (at(&raw mut size), at(place.as_mut_ptr()));
    for (name, vendor, size, data) in [
        (0, vendor, sized, placed),
        (at(&name), 0, sized, placed),
        (at(&name), vendor, 0, placed),
        (at(&name), vendor, sized, 0),
        (at(&name), vendor, sized, NOWHERE),
        (at(&name), vendor, at(b"\x08\0\0\0\0\0\0\0"), placed),
    ] {
        same!(run!(get_variable(name, vendor, 0, size, data)), BAD);
    }
    same!((size, place), (8, [0; 8]));
    // No room, and no address, is how a program asks for the size.
    size = 0;
    let status = run!(get_variable(at(&name), vendor, 0, sized, 0));
    same!((status, size), (Status::BUFFER_TOO_SMALL, 3));

    // A name that does not end in the bytes there are, one that is not there, and little room.
    let mut whose = OURS;
    let mut next = |size: &mut u64, name: &mut [u16]| {
        let name = at(name.as_mut_ptr());
        run!(get_next_variable_name(at(size), name, at(&raw mut whose)))
    };
    let mut none = text::<8>("None");
    for (mut size, said) in [(0, BAD), (8, BAD), (9, BAD), (16, BAD)] {
        same!(next(&mut size, &mut none), said);
    }
    let (mut first, mut size) = ([0; 1], 2);
    same!(next(&mut size, &mut first), Status::BUFFER_TOO_SMALL);
    same!((size > 2, first), (true, [0]));
    same!(run!(get_next_variable_name(0, at(&name), vendor)), BAD);
    same!(set("Test", &OURS, 0, b""), DONE);
}

/// Fills the store, and empties it again.
fn full() {
    let (status, [capacity, left, largest]) = space(BOTH);
    same!(
        (status, left <= capacity, largest <= left),
        (DONE, true, true)
    );
    for (attributes, said) in [
        (0, BAD),
        (4, BAD),
        (0x100 | BOOT, BAD),
        (0x20 | BOOT, Status::UNSUPPORTED),
    ] {
        same!(space(attributes).0, said);
    }
    // One can have as much as was said, with its name, and not much more.
    let (status, data) = pool(4, largest + 8);
    same!(status, DONE);
    for (name, size, said) in [
        ("a", largest - 2, DONE),
        ("a", 0, DONE),
        ("ab", largest - 4, DONE),
        ("ab", 0, DONE),
        ("ab", largest + 8, Status::OUT_OF_RESOURCES),
    ] {
        let name = text::<8>(name);
        let status = run!(set_variable(at(&name), at(&OURS), BOOT, size, data));
        same!(status, said);
    }
    same!(call!(free_pool(data)), DONE);
    let block = [0x5a_u8; 8192];
    let names: [[u8; 2]; 32] =
        core::array::from_fn(|i| [b'a' + (i / 16) as u8, b'a' + (i % 16) as u8]);
    let name = |i: usize| core::str::from_utf8(&names[i]).unwrap_or_default();
    let fit = (0..32)
        .take_while(|&i| set(name(i), &OURS, BOOT, &block) == DONE)
        .count();
    same!((1..32).contains(&fit), true);
    same!(
        set(name(fit), &OURS, BOOT, &block),
        Status::OUT_OF_RESOURCES
    );
    // Nothing was lost by the attempt, or by one to make a variable longer.
    same!(
        set(name(0), &OURS, BOOT | APPEND, &block),
        Status::OUT_OF_RESOURCES
    );
    let (status, _, size, data) = get::<8192>(name(0), &OURS);
    same!((status, size, data == block), (DONE, 8192, true));
    same!(walk().1, fit as u32);
    for i in 0..fit {
        same!(set(name(i), &OURS, 0, b""), DONE);
    }
    same!(space(BOTH), (DONE, [capacity, left, largest]));
}

fn time() {
    let mut now = Time {
        year: 0,
        month: 0,
        day: 0,
        hour: 0,
        minute: 0,
        second: 0,
        padding: 0,
        nanosecond: 0,
        time_zone: 0,
        daylight: 0,
        padding_2: 0,
    };
    let place = at(&raw mut now);
    let mut exact = [0_u32; 3];
    same!(run!(get_time(place, at(exact.as_mut_ptr()))), DONE);
    same!(
        (now.year >= 2025, now.time_zone, exact[0]),
        (true, Time::LOCAL, 1)
    );
    for (time, exact) in [(0, 0), (NOWHERE, 0), (place, NOWHERE)] {
        same!(run!(get_time(time, exact)), BAD);
    }
    // The end of a leap day.
    let leap = Time {
        year: 2028,
        month: 2,
        day: 29,
        hour: 23,
        minute: 59,
        second: 59,
        time_zone: -60,
        daylight: 1,
        ..now
    };
    same!(run!(set_time(at(&leap))), DONE);
    same!(run!(get_time(place, 0)), DONE);
    let same_day = now == leap;
    let next_day = Time {
        month: 3,
        day: 1,
        hour: 0,
        minute: 0,
        second: now.second,
        ..leap
    };
    same!(same_day || now == next_day, true);
    for wrong in [
        Time { year: 2027, ..leap },
        Time { year: 1969, ..leap },
        Time {
            year: 2107,
            month: 1,
            ..leap
        },
        Time { month: 13, ..leap },
        Time { month: 0, ..leap },
        Time { day: 0, ..leap },
        Time { hour: 24, ..leap },
        Time { minute: 60, ..leap },
        Time { second: 60, ..leap },
        Time {
            nanosecond: 1_000_000_000,
            ..leap
        },
        Time {
            time_zone: 1441,
            ..leap
        },
        Time {
            daylight: 4,
            ..leap
        },
    ] {
        same!(run!(set_time(at(&wrong))), BAD);
    }
    for wrong in [0, NOWHERE] {
        same!(run!(set_time(wrong)), BAD);
    }
}
