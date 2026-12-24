// SPDX-License-Identifier: MIT
//! Handles, protocols, and the ways to find them.

use lean_boot_uefi::protocols::{DEVICE_PATH, LOADED_IMAGE};
use lean_boot_uefi::tables::OpenProtocolInformation;
use lean_boot_uefi::{Address, Guid, Handle, Status};

use crate::drivers;
use crate::guest::{NOWHERE, at, call, conclude, handle, read, same, write};

pub(crate) const A: Guid = Guid::new(0xa, 0, 0, [1; 8]);
pub(crate) const B: Guid = Guid::new(0xb, 0, 0, [2; 8]);
const BAD: Status = Status::INVALID_PARAMETER;
const DONE: Status = Status::SUCCESS;
/// How a protocol is opened.
const GET: u32 = 2;
const TEST: u32 = 4;
const BY_DRIVER: u32 = 0x10;
const EXCLUSIVE: u32 = 0x20;

/// Puts a protocol on a handle, or on a new one.
pub(crate) fn install(on: Handle, guid: &Guid, interface: Address) -> (Status, Handle) {
    let mut handle = on;
    let place = at(&raw mut handle);
    let status = call!(install_protocol_interface(place, at(guid), 0, interface));
    (status, handle)
}

pub(crate) fn uninstall(from: Handle, guid: &Guid, interface: Address) -> Status {
    call!(uninstall_protocol_interface(from, at(guid), interface))
}

fn handle_protocol(of: Handle, guid: &Guid) -> (Status, Address) {
    let mut interface = 0;
    let status = call!(handle_protocol(of, at(guid), at(&raw mut interface)));
    (status, interface)
}

fn open(of: Handle, agent: Handle, controller: Handle, attributes: u32) -> Status {
    let mut interface = 0_u64;
    call!(open_protocol(
        of,
        at(&A),
        at(&raw mut interface),
        agent,
        controller,
        attributes
    ))
}

/// The handles with a protocol: how many, and the first.
fn located(guid: &Guid) -> (Status, u64, Handle) {
    let (mut count, mut block) = (0_u64, 0_u64);
    let (c, b) = (at(&raw mut count), at(&raw mut block));
    let status = call!(locate_handle_buffer(2, at(guid), 0, c, b));
    let first = if block == 0 { 0 } else { read(block) };
    same!(block == 0 || call!(free_pool(block)) == DONE, true);
    (status, count, first)
}

pub(crate) fn test() -> Status {
    install_and_find();
    wrong();
    lists();
    opening();
    watching();
    paths();
    drivers::test();
    conclude("handles")
}

fn install_and_find() {
    let (status, h) = install(0, &A, 0x11);
    same!((status, h != 0), (DONE, true));
    same!(install(h, &B, 0), (DONE, h));
    same!(install(h, &A, 0x12), (BAD, h));
    same!(handle_protocol(h, &A), (DONE, 0x11));
    same!(handle_protocol(h, &B), (DONE, 0));
    same!(handle_protocol(h, &DEVICE_PATH), (Status::UNSUPPORTED, 0));
    let (_, other) = install(0, &A, 0x13);
    same!(located(&A), (DONE, 2, h));

    let mut found = 0;
    let place = at(&raw mut found);
    same!(call!(locate_protocol(at(&A), 0, place)), DONE);
    same!(found, 0x11);
    let mut size = 8_u64;
    let (s, mut buffer) = (at(&raw mut size), [0_u64; 4]);
    let b = at(buffer.as_mut_ptr());
    same!(
        call!(locate_handle(2, at(&A), 0, s, b)),
        Status::BUFFER_TOO_SMALL
    );
    same!((size, buffer), (16, [0; 4]));
    same!(call!(locate_handle(2, at(&A), 0, s, b)), DONE);
    same!((size, buffer), (16, [h, other, 0, 0]));
    write(s, 0_u64);
    same!(
        call!(locate_handle(0, 0, 0, s, 0)),
        Status::BUFFER_TOO_SMALL
    );
    same!(size >= 32, true);

    let (mut list, mut count) = (0_u64, 0_u64);
    let (l, c) = (at(&raw mut list), at(&raw mut count));
    same!(call!(protocols_per_handle(h, l, c)), DONE);
    let guids = [0, 8].map(|i| read::<Guid>(read(list + i)));
    same!((count, guids), (2, [A, B]));
    same!(call!(free_pool(list)), DONE);

    let reinstall = |old, new| call!(reinstall_protocol_interface(h, at(&A), old, new));
    same!(reinstall(0x12, 0x14), Status::NOT_FOUND);
    same!(reinstall(0x11, 0x14), DONE);
    same!(handle_protocol(h, &A), (DONE, 0x14));
    same!(uninstall(h, &A, 0x11), Status::NOT_FOUND);
    same!(uninstall(h, &A, 0x14), DONE);
    same!(uninstall(h, &B, 0), DONE);
    // The handle went with its last protocol.
    same!(handle_protocol(h, &B), (BAD, 0));
    same!(uninstall(other, &A, 0x13), DONE);
    same!(located(&A), (Status::NOT_FOUND, 0, 0));
}

fn wrong() {
    let own = handle();
    let mut place = 0_u64;
    let p = at(&raw mut place);
    let (a, image) = (at(&A), at(&LOADED_IMAGE));
    same!(install(77, &A, 0), (BAD, 77));
    for (h, guid, kind) in [
        (0, a, 0),
        (NOWHERE, a, 0),
        (a, a, 0),
        (p, 0, 0),
        (p, NOWHERE, 0),
        (p, a, 1),
    ] {
        same!(call!(install_protocol_interface(h, guid, kind, 0)), BAD);
    }
    same!(uninstall(77, &A, 0), BAD);
    same!(call!(uninstall_protocol_interface(own, 0, 0)), BAD);
    same!(call!(reinstall_protocol_interface(own, NOWHERE, 0, 0)), BAD);
    for (h, guid, place) in [
        (0, image, p),
        (77, image, p),
        (own, 0, p),
        (own, NOWHERE, p),
        (own, image, 0),
        (own, image, NOWHERE),
        (own, image, image),
    ] {
        same!(call!(handle_protocol(h, guid, place)), BAD);
        same!(call!(open_protocol(h, guid, place, own, 0, GET)), BAD);
    }
    same!(call!(open_protocol(own, image, p, own, 0, 0)), BAD);
    same!(call!(open_protocol(own, image, p, own, 0, 0x40)), BAD);
    same!(call!(open_protocol(own, image, p, 0, 0, BY_DRIVER)), BAD);
    same!(call!(close_protocol(own, image, 77, 0)), BAD);
    same!(call!(close_protocol(own, NOWHERE, own, 0)), BAD);
    same!(call!(open_protocol_information(own, 0, p, p)), BAD);
    same!(call!(open_protocol_information(own, image, 0, p)), BAD);
    same!(
        call!(open_protocol_information(77, image, p, p)),
        Status::NOT_FOUND
    );
    same!(call!(protocols_per_handle(77, p, p)), BAD);
    same!(call!(protocols_per_handle(own, 0, p)), BAD);
    same!(call!(protocols_per_handle(own, p, NOWHERE)), BAD);
    for (kind, guid, key, count, block) in [
        (3, image, 0, p, p),
        (2, 0, 0, p, p),
        (1, 0, 0, p, p),
        (2, image, 0, 0, p),
        (2, image, 0, p, NOWHERE),
    ] {
        same!(
            call!(locate_handle_buffer(kind, guid, key, count, block)),
            BAD
        );
    }
    write(p, 80_u64);
    same!(call!(locate_handle(2, image, 0, 0, 0)), BAD);
    same!(call!(locate_handle(2, image, 0, p, NOWHERE)), BAD);
    same!(call!(locate_protocol(0, 0, p)), BAD);
    same!(call!(locate_protocol(image, 0, 0)), BAD);
    same!(call!(locate_protocol(a, 0, p)), Status::NOT_FOUND);
    same!(call!(register_protocol_notify(a, 77, p)), BAD);
    same!(call!(locate_device_path(image, p, p)), BAD);
}

/// Calls a service that takes a list with a list of this many pairs, which are 32 or 33.
macro_rules! long_list {
    ($name:ident, $first:expr, $list:expr; $($i:literal)*) => {{
        type Long = unsafe extern "efiapi" fn(u64 $(, long_list!(@ $i))*) -> Status;
        let function = crate::guest::boot().$name;
        // SAFETY: the service takes any number of arguments, which are passed in the same way.
        let function = unsafe { core::mem::transmute::<*const (), Long>(function as *const ()) };
        let list: &[u64] = $list;
        // SAFETY: the list ends with a 0.
        unsafe { function($first $(, list.get($i).copied().unwrap_or(0))*) }
    }};
    (@ $i:literal) => { u64 };
}

/// The longest list, and one that is too long.
fn long_lists() {
    let guids: [Guid; 33] = core::array::from_fn(|i| Guid::new(0x100 + i as u32, 0, 0, [3; 8]));
    let pairs: [u64; 66] = core::array::from_fn(|i| match guids.get(i / 2) {
        Some(guid) if i % 2 == 0 => at(guid),
        _ => i as u64,
    });
    let long = pairs.get(..64).unwrap_or_default();
    let mut h = 0_u64;
    let p = at(&raw mut h);
    macro_rules! call_long {
        ($name:ident, $first:expr, $list:expr) => {
            long_list!($name, $first, $list; 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19
                20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46
                47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62 63 64 65 66)
        };
    }
    same!(
        call_long!(install_multiple, p, &pairs),
        Status::OUT_OF_RESOURCES
    );
    same!(call_long!(install_multiple, p, long), DONE);
    let good = guids.iter().zip(0_u64..).take(32);
    let good = good.filter(|(guid, i)| handle_protocol(h, guid) == (DONE, 2 * i + 1));
    same!(good.count(), 32);
    same!(call_long!(uninstall_multiple, h, long), DONE);
    same!(
        call!(locate_handle(2, at(&guids), 0, p, p)),
        Status::NOT_FOUND
    );
}

/// The services that take a list.
fn lists() {
    let (a, b) = (at(&A), at(&B));
    let mut h = 0;
    let p = at(&raw mut h);
    same!(
        call!(install_multiple(p, a, 1, b, 2, 0, 0, 0, 0, 0, 0)),
        DONE
    );
    same!(
        (handle_protocol(h, &A), handle_protocol(h, &B)),
        ((DONE, 1), (DONE, 2))
    );
    // One that is not there, or is named twice, keeps them all, though the others are the last
    // ones of the handle.
    for (guid, interface) in [(at(&LOADED_IMAGE), 3), (a, 1)] {
        same!(
            call!(uninstall_multiple(
                h, a, 1, b, 2, guid, interface, 0, 0, 0, 0
            )),
            BAD
        );
        same!(
            (handle_protocol(h, &A), handle_protocol(h, &B)),
            ((DONE, 1), (DONE, 2))
        );
    }
    // The second is there already, so the first does not stay. The list goes onto the stack.
    let (c, d) = (Guid::new(0xc, 0, 0, [0; 8]), Guid::new(0xd, 0, 0, [0; 8]));
    let e = Guid::new(0xe, 0, 0, [0; 8]);
    let known = call!(install_multiple(
        p,
        at(&c),
        3,
        at(&d),
        4,
        at(&e),
        5,
        b,
        6,
        0,
        0
    ));
    same!(
        (known, handle_protocol(h, &c).0),
        (BAD, Status::UNSUPPORTED)
    );
    same!(
        call!(install_multiple(
            p,
            at(&c),
            3,
            at(&d),
            4,
            at(&e),
            5,
            0,
            0,
            0,
            0
        )),
        DONE
    );
    same!(handle_protocol(h, &e), (DONE, 5));
    // With one that is not there, the others stay.
    same!(
        call!(uninstall_multiple(
            h,
            at(&c),
            3,
            at(&d),
            9,
            0,
            0,
            0,
            0,
            0,
            0
        )),
        BAD
    );
    same!(handle_protocol(h, &c), (DONE, 3));
    same!(
        call!(uninstall_multiple(
            h,
            at(&c),
            3,
            at(&d),
            4,
            at(&e),
            5,
            a,
            1,
            0,
            0
        )),
        DONE
    );
    same!(uninstall(h, &B, 2), DONE);
    h = 0;
    same!(
        call!(install_multiple(p, NOWHERE, 1, 0, 0, 0, 0, 0, 0, 0, 0)),
        BAD
    );
    same!(
        call!(install_multiple(0, a, 1, 0, 0, 0, 0, 0, 0, 0, 0)),
        BAD
    );
    same!(
        call!(uninstall_multiple(77, a, 1, 0, 0, 0, 0, 0, 0, 0, 0)),
        BAD
    );
    same!(h, 0);
    long_lists();
}

fn opening() {
    let own = handle();
    let (_, h) = install(0, &A, 1);
    let (_, second) = install(0, &B, 1);
    same!(call!(open_protocol(h, at(&A), 0, own, 0, TEST)), DONE);
    same!(
        call!(open_protocol(h, at(&DEVICE_PATH), 0, own, 0, TEST)),
        Status::UNSUPPORTED
    );
    // One that is not there gives no interface.
    let mut found = 5_u64;
    let missing = call!(open_protocol(
        h,
        at(&DEVICE_PATH),
        at(&raw mut found),
        own,
        0,
        GET
    ));
    same!((missing, found), (Status::UNSUPPORTED, 0));
    same!(open(h, own, 0, GET), DONE);
    same!(open(h, own, second, BY_DRIVER), DONE);
    same!(open(h, own, second, BY_DRIVER), Status::ALREADY_STARTED);
    // The same driver has it, though for another controller. It gets the interface.
    let mut found = 0_u64;
    let again = call!(open_protocol(
        h,
        at(&A),
        at(&raw mut found),
        own,
        h,
        BY_DRIVER
    ));
    same!((again, found), (Status::ALREADY_STARTED, 1));
    same!(open(h, second, h, BY_DRIVER), Status::ACCESS_DENIED);
    // It is in use by a driver that is none, so it cannot be made to let go.
    same!(open(h, second, 0, EXCLUSIVE), Status::ACCESS_DENIED);
    same!(uninstall(h, &A, 1), Status::ACCESS_DENIED);
    let (mut list, mut count) = (0_u64, 0_u64);
    let (l, c) = (at(&raw mut list), at(&raw mut count));
    same!(call!(open_protocol_information(h, at(&A), l, c)), DONE);
    let wanted = OpenProtocolInformation {
        agent: own,
        controller: second,
        attributes: 0x10,
        count: 1,
    };
    let found = (0..count).any(|i| read::<OpenProtocolInformation>(list + 24 * i) == wanted);
    same!((count > 0, found), (true, true));
    same!(call!(free_pool(list)), DONE);
    same!(call!(close_protocol(h, at(&A), own, second)), DONE);
    same!(
        call!(close_protocol(h, at(&A), own, second)),
        Status::NOT_FOUND
    );
    same!(open(h, second, 0, EXCLUSIVE), DONE);
    same!(open(h, own, second, BY_DRIVER), Status::ACCESS_DENIED);
    same!(call!(close_protocol(h, at(&A), second, 0)), DONE);
    same!(uninstall(h, &A, 1), DONE);
    same!(uninstall(second, &B, 1), DONE);
}

/// Who asks to be told of a protocol is told.
fn watching() {
    let mut event = 0;
    same!(call!(create_event(0, 0, 0, 0, at(&raw mut event))), DONE);
    let (_, early) = install(0, &A, 9);
    let mut key = 0_u64;
    same!(
        call!(register_protocol_notify(at(&A), event, at(&raw mut key))),
        DONE
    );
    same!(call!(check_event(event)), Status::NOT_READY);
    let (_, first) = install(0, &A, 1);
    let (_, second) = install(0, &A, 2);
    same!(call!(check_event(event)), DONE);
    let (mut size, mut found) = (0_u64, 0_u64);
    let mut next = |room| {
        size = room;
        let s = at(&raw mut size);
        (
            call!(locate_handle(1, 0, key, s, at(&raw mut found))),
            found,
        )
    };
    same!(next(0).0, Status::BUFFER_TOO_SMALL);
    // News is not lost on a bad place.
    let mut room = 8_u64;
    let room = at(&raw mut room);
    same!(call!(locate_handle(1, 0, key, room, NOWHERE)), BAD);
    // What was there before comes first.
    same!(next(8), (DONE, early));
    same!(uninstall(early, &A, 9), DONE);
    same!(next(8), (DONE, first));
    let mut interface = 0_u64;
    same!(
        call!(locate_protocol(at(&A), key, at(&raw mut interface))),
        DONE
    );
    same!(interface, 2);
    same!(next(8).0, Status::NOT_FOUND);
    same!(
        call!(locate_handle(1, 0, 0, at(&raw mut interface), 0)),
        BAD
    );
    // What comes and goes is no news, however much of it there is.
    let mut good = 0;
    for _ in 0..300 {
        let (status, passing) = install(0, &A, 3);
        good += u32::from(status == DONE && uninstall(passing, &A, 3) == DONE);
    }
    same!((good, next(8).0), (300, Status::NOT_FOUND));
    // Without room for the news, an interface stays as it was. One handle for each of the 256
    // places is the most the table of news holds.
    let mut others = [0; 256];
    for place in &mut others {
        let (status, other) = install(0, &A, 3);
        good += u32::from(status == DONE);
        *place = other;
    }
    same!(good, 556);
    let reinstall = |old, new| call!(reinstall_protocol_interface(first, at(&A), old, new));
    same!(reinstall(1, 5), Status::OUT_OF_RESOURCES);
    same!(handle_protocol(first, &A), (DONE, 1));
    for &other in &others {
        good += u32::from(uninstall(other, &A, 3) == DONE);
    }
    same!(good, 812);
    same!(reinstall(1, 5), DONE);
    same!(next(8), (DONE, first));
    same!(call!(close_event(event)), DONE);
    same!(uninstall(first, &A, 5), DONE);
    same!(uninstall(second, &A, 2), DONE);
}

/// `LocateDevicePath`.
fn paths() {
    // Vendor nodes of 4 bytes, and the end.
    let short = [1, 4, 4, 0, 0x7f, 0xff, 4, 0_u8];
    let long = [1, 4, 4, 0, 1, 5, 4, 0, 0x7f, 0xff, 4, 0_u8];
    let other = [1, 6, 4, 0, 0x7f, 0xff, 4, 0_u8];
    let endless = [1, 4, 0, 0, 0, 0, 0, 0_u8];
    let (_, h) = install(0, &DEVICE_PATH, at(&short));
    same!(install(h, &A, 1).0, DONE);
    let mut place = at(&long);
    let mut found = 0;
    let (p, f) = (at(&raw mut place), at(&raw mut found));
    same!(call!(locate_device_path(at(&A), p, f)), DONE);
    same!((found, place), (h, at(&long) + 4));
    write(p, at(&other));
    same!(call!(locate_device_path(at(&A), p, f)), Status::NOT_FOUND);
    write(p, at(&endless));
    same!(call!(locate_device_path(at(&A), p, f)), BAD);
    for (guid, path, device) in [(0, p, f), (at(&A), 0, f), (at(&A), p, 0)] {
        same!(call!(locate_device_path(guid, path, device)), BAD);
    }
    // The same path cannot be on two handles, if both come through the list.
    let again = [1, 4, 4, 0, 0x7f, 0xff, 4, 0_u8];
    write(f, 0_u64);
    let twice = call!(install_multiple(
        f,
        at(&DEVICE_PATH),
        at(&again),
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0
    ));
    same!(twice, Status::ALREADY_STARTED);
    same!(uninstall(h, &A, 1), DONE);
    same!(uninstall(h, &DEVICE_PATH, at(&short)), DONE);
}
