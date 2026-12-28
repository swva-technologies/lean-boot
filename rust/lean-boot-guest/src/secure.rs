// SPDX-License-Identifier: MIT
//! Secure Boot, with this program on a list: what a program sees of it, and what it cannot load.

use lean_boot_uefi::protocols::LoadedImage;
use lean_boot_uefi::{Guid, Status};

use crate::child::own;
use crate::guest::{Options, at, call, conclude, handle, read, same, write};
use crate::images::{Copy, byte4};
use crate::memory::pool;
use crate::variables::{BOTH, GLOBAL, get, set};

/// Whose the lists are.
pub(crate) const DATABASE: Guid = Guid::new(
    0xd719_b2cb,
    0x3d3a,
    0x4596,
    [0xa3, 0xbc, 0xda, 0xd0, 0x0e, 0x67, 0x65, 0x6f],
);
const DONE: Status = Status::SUCCESS;
const DENIED: Status = Status::ACCESS_DENIED;

/// Checks that nobody can write the variables of Secure Boot, whether it is on or not.
pub(crate) fn protected() {
    for (name, vendor) in [
        ("SecureBoot", &GLOBAL),
        ("SetupMode", &GLOBAL),
        ("PK", &GLOBAL),
        ("KEK", &GLOBAL),
        ("db", &DATABASE),
        ("dbx", &DATABASE),
    ] {
        same!(set(name, vendor, BOTH, b"x"), Status::WRITE_PROTECTED);
        same!(
            set(name, vendor, BOTH | 0x40, b"x"),
            Status::WRITE_PROTECTED
        );
        same!(set(name, vendor, 0, b""), Status::WRITE_PROTECTED);
    }
}

/// The variable `db` has `N` bytes, and what lies before the list with this program is a list without programs.
pub(crate) fn test<const N: usize>(options: &Options, before: usize) -> Status {
    protected();
    same!(get::<1>("SecureBoot", &GLOBAL), (DONE, BOTH, 1, [1]));
    same!(get::<1>("SetupMode", &GLOBAL), (DONE, BOTH, 1, [0]));
    let (status, attributes, size, lists) = get::<N>("db", &DATABASE);
    same!((status, attributes, size), (DONE, BOTH, N as u64));
    for at in [0, before] {
        let length = if at == before { 76 } else { 28 };
        same!(&lists[at..at + 4], &[0x26, 0x16, 0xc4, 0xc1]);
        same!(
            &lists[at + 16..at + 28],
            &[length, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0]
        );
    }
    same!(get::<1>("dbx", &DATABASE).0, Status::NOT_FOUND);

    // What is hashed cannot change: the machine, the time, the entry, and the last bytes of the file.
    let copy = Copy::new(options);
    let end = copy.file + copy.length - copy.headers;
    for offset in [4, 8, 40, 92, 136, end - 2] {
        let old: [u8; 2] = read(copy.headers + offset);
        same!(copy.with(offset, old), DONE);
        same!(copy.with(offset, [old[0] ^ 1, old[1]]), DENIED);
    }
    // The checksum is not hashed, and it stays as it is in the memory of the caller.
    write(copy.headers + 88, 0x1234_5678_u32);
    same!(copy.with(90, [7, 7]), DONE);
    same!(byte4(copy.headers + 88), 0x1234_5678);
    // Signatures that are not there.
    same!(copy.with(172, [8, 0]), DENIED);
    copy.free();

    // Signatures at the end of the file, and then a byte more.
    let (_, block) = pool(2, options.length + 9);
    let headers = block + u64::from(byte4(options.file + 0x3c));
    let load = |length| {
        let mut image = 0;
        let file = (block, length);
        let status = call!(load_image(
            0,
            handle(),
            0,
            file.0,
            file.1,
            at(&raw mut image)
        ));
        if status == DONE {
            // What is not hashed is not in the program's memory either.
            let base = read::<LoadedImage>(own(image)).base;
            let headers = base + u64::from(byte4(options.file + 0x3c));
            same!(byte4(headers + 88), 0);
            same!((byte4(headers + 168), byte4(headers + 172)), (0, 0));
            same!(call!(unload_image(image)), DONE);
        }
        status
    };
    call!(set_mem(block, options.length + 9, 0xa5));
    call!(copy_mem(block, options.file, options.length));
    same!(load(options.length), DONE);
    same!(load(options.length + 8), DENIED);
    write(headers + 88, 0x1234_5678_u32);
    write(headers + 168, options.length as u32);
    write(headers + 172, 8_u32);
    same!(load(options.length + 8), DONE);
    same!(load(options.length + 9), DENIED);
    same!(load(options.length), DENIED);
    same!(load(0), DENIED);
    same!(call!(free_pool(block)), DONE);
    conclude("Secure Boot")
}
