// SPDX-License-Identifier: MIT
//! The protocols that work on device paths.

use lean_boot_uefi::Address;
use lean_boot_uefi::devices::{PATH_TO_TEXT, PATH_UTILITIES, PathToText, PathUtilities};
use lean_boot_uefi::protocols::DEVICE_PATH;

use crate::devices::{ask, handles, protocol};
use crate::guest::{NOWHERE, at, call, read, same, system, write};

/// Whether there are these bytes at an address.
fn holds(at: Address, bytes: &[u8]) -> bool {
    at != 0 && (at..).zip(bytes).all(|(at, &byte)| read::<u8>(at) == byte)
}

/// Whether there is this text at an address, with a 0 after it.
fn says(at: Address, text: &str) -> bool {
    let units = text.encode_utf16().chain([0]);
    at != 0
        && (at..)
            .step_by(2)
            .zip(units)
            .all(|(at, unit)| read::<u16>(at) == unit)
}

pub(crate) fn test() {
    let (found, count) = handles(&PATH_UTILITIES);
    same!(count, 1);
    let tools = read::<PathUtilities>(protocol(found[0], &PATH_UTILITIES));
    let texts = read::<PathToText>(protocol(found[0], &PATH_TO_TEXT));

    let device = protocol(system().console_out_handle, &DEVICE_PATH);
    same!(ask!(tools, size(device)), 32);
    let node = ask!(tools, create_node(4, 4, 8));
    same!(holds(node, &[4, 4, 8, 0, 0, 0, 0, 0]), true);
    write(node + 4, u16::from(b'x'));
    let whole = ask!(tools, append_node(device, node));
    same!(ask!(tools, size(whole)), 40);
    same!(
        holds(whole + 28, &[4, 4, 8, 0, b'x', 0, 0, 0, 0x7f, 0xff, 4, 0]),
        true
    );
    let base = read::<u64>(device + 20).to_le_bytes();
    let name = ask!(texts, path(whole, 0, 0));
    let start = "VenHw(837DCA9E-E874-4D82-B29A-23FE0E23D1E2,";
    same!(says(name + 2 * (start.len() as u64 + 16), ")/x"), true);
    let start = start.encode_utf16();
    same!(
        (name..)
            .step_by(2)
            .zip(start)
            .all(|(at, unit)| read::<u16>(at) == unit),
        true
    );
    same!(base[3], 0xa);
    same!(says(ask!(texts, node(node, 1, 1)), "x"), true);

    let end = [0x7f_u8, 0xff, 4, 0];
    let copy = ask!(tools, duplicate(whole));
    same!((copy != whole, ask!(tools, size(copy))), (true, 40));
    let twice = ask!(tools, append_path(whole, whole));
    same!(ask!(tools, size(twice)), 76);
    // An address of 0 is an empty path, where one is allowed.
    for (new, length) in [
        (ask!(tools, append_path(0, whole)), 40),
        (ask!(tools, append_path(whole, 0)), 40),
        (ask!(tools, append_path(0, 0)), 4),
        (ask!(tools, append_node(0, node)), 12),
        (ask!(tools, append_node(whole, 0)), 40),
        (ask!(tools, append_node(0, 0)), 4),
        (ask!(tools, append_instance(0, whole)), 40),
    ] {
        same!(ask!(tools, size(new)), length);
        same!(call!(free_pool(new)), lean_boot_uefi::Status::SUCCESS);
    }
    same!(holds(ask!(tools, append_path(0, 0)), &end), true);

    let two = ask!(tools, append_instance(whole, device));
    same!(
        (
            ask!(tools, is_multiple(two)),
            ask!(tools, is_multiple(whole))
        ),
        (1, 0)
    );
    let (mut place, mut length) = (two, 0_u64);
    for (size, last) in [(40, false), (32, true)] {
        let one = ask!(
            tools,
            next_instance(at(&raw mut place), at(&raw mut length))
        );
        same!((one != 0, read::<u64>(at(&raw const length))), (true, size));
        same!(ask!(tools, size(one)), size);
        same!(read::<u64>(at(&raw const place)) == 0, last);
    }
    same!(
        ask!(
            tools,
            next_instance(at(&raw mut place), at(&raw mut length))
        ),
        0
    );
    same!(read::<u64>(at(&raw const length)), 0);
    // Nobody has to ask for the size.
    place = two;
    same!(ask!(tools, next_instance(at(&raw mut place), 0)) != 0, true);
    same!(read::<u64>(at(&raw const place)) == two + 40, true);

    // Two paths that are too long together.
    let node = ask!(tools, create_node(4, 4, 3000));
    let long = ask!(tools, append_node(0, node));
    same!(ask!(tools, size(long)), 3004);
    same!(ask!(tools, append_path(long, long)), 0);

    let endless = [4_u8, 4, 3, 0, 0, 0, 0, 0];
    for bad in [0, NOWHERE, at(&endless)] {
        same!(ask!(tools, size(bad)), 0);
        same!(ask!(tools, duplicate(bad)), 0);
        same!(ask!(tools, append_instance(whole, bad)), 0);
        same!(ask!(tools, is_multiple(bad)), 0);
        same!(ask!(texts, path(bad, 0, 0)), 0);
        same!(ask!(texts, node(bad, 0, 0)), 0);
    }
    same!(ask!(tools, append_node(whole, at(&endless))), 0);
    same!(ask!(tools, create_node(1, 1, 3)), 0);
}
