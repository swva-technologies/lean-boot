// SPDX-License-Identifier: MIT
//! The memory services.

use core::arch::asm;

use lean_boot_uefi::protocols::{DEVICE_TREE_TABLE, LOADED_IMAGE, LoadedImage};
use lean_boot_uefi::{Address, Handle, Status};

use crate::guest::{NOWHERE, at, call, conclude, console, handle, read, same, write};
use crate::tables::find;

const PAGE: u64 = 4096;
const ANY: u32 = 0;
const BELOW: u32 = 1;
const THERE: u32 = 2;
/// Memory types: a program's code, its data, the boot services' code, and what is free.
const CODE: u32 = 1;
const DATA: u32 = 2;
const BOOT_CODE: u32 = 3;
const BOOT_DATA: u32 = 4;
const FREE: u32 = 7;

/// Allocates pages, and gives the status and the address.
pub(crate) fn pages(mode: u32, kind: u32, count: u64, address: Address) -> (Status, Address) {
    let mut place = address;
    let status = call!(allocate_pages(mode, kind, count, at(&raw mut place)));
    (status, place)
}

/// Allocates a block of the pool.
pub(crate) fn pool(kind: u32, size: u64) -> (Status, Address) {
    let mut place = 0;
    let status = call!(allocate_pool(kind, size, at(&raw mut place)));
    (status, place)
}

/// Reads the memory map. Gives what is asked of its descriptors, and the map's key. Each is a
/// kind, a start, a virtual address, a number of pages and the attributes.
pub(crate) fn map<T>(ask: impl FnOnce(&[[u64; 5]]) -> T) -> (T, u64) {
    let (answer, said) = read_map(ask);
    same!((said.0, said.1, said.2), (Status::SUCCESS, 40, 1));
    (answer, said.3)
}

/// The map's key alone. It is not counted as a check, since it is asked very often.
pub(crate) fn key() -> u64 {
    read_map(|_| ()).1.3
}

/// What is asked of the map's descriptors, with the status, their size, their version and the key.
fn read_map<T>(ask: impl FnOnce(&[[u64; 5]]) -> T) -> (T, (Status, u64, u32, u64)) {
    let mut map = [[0_u64; 5]; 200];
    let (mut size, mut key, mut step, mut version) = (8000_u64, 0_u64, 0_u64, 0_u32);
    let status = call!(get_memory_map(
        at(&raw mut size),
        at(map.as_mut_ptr()),
        at(&raw mut key),
        at(&raw mut step),
        at(&raw mut version),
    ));
    let used = map.get(..(size / 40) as usize).unwrap_or_default();
    (ask(used), (status, step, version, key))
}

/// The kind of memory an address is, and the map's key.
pub(crate) fn kind_of(address: Address) -> (Option<u32>, u64) {
    map(|all| {
        let holds = |d: &&[u64; 5]| address.checked_sub(d[1]).is_some_and(|a| a / PAGE < d[3]);
        all.iter().find(holds).map(|d| d[0] as u32)
    })
}

pub(crate) fn test() -> Status {
    allocations();
    the_map();
    wrong();
    code();
    conclude("memory")
}

fn allocations() {
    let (status, start) = pages(ANY, DATA, 3, NOWHERE);
    same!((status, start % PAGE), (Status::SUCCESS, 0));
    let last = start.saturating_add(3 * PAGE - 8);
    write::<u64>(last, 5);
    same!((read::<u64>(last), kind_of(last).0), (5, Some(DATA)));
    // The same place is taken now, and is not when it is given back.
    same!(pages(THERE, DATA, 1, start).0, Status::NOT_FOUND);
    same!(call!(free_pages(start, 3)), Status::SUCCESS);
    same!(kind_of(start).0, Some(FREE));
    same!(call!(free_pages(start, 3)), Status::NOT_FOUND);
    same!(pages(THERE, DATA, 1, start), (Status::SUCCESS, start));
    same!(call!(free_pages(start, 1)), Status::SUCCESS);
    let (status, low) = pages(BELOW, DATA, 1, start);
    same!((status, low < start), (Status::SUCCESS, true));
    same!(call!(free_pages(low, 1)), Status::SUCCESS);

    let (status, block) = pool(DATA, 100);
    same!((status, block % 8), (Status::SUCCESS, 0));
    call!(set_mem(block, 100, 7));
    same!(read::<u8>(block.saturating_add(99)), 7);
    same!(call!(free_pool(block)), Status::SUCCESS);
    same!(call!(free_pool(block)), Status::INVALID_PARAMETER);
}

fn the_map() {
    let (_, before) = kind_of(0);
    same!(kind_of(0).1, before);
    let (_, block) = pool(DATA, 4097);
    same!(kind_of(0).1 == before, false);
    same!(call!(free_pool(block)), Status::SUCCESS);
    // Small blocks share a region, so after the first the map stays as it is, and so does its key.
    let (_, first) = pool(DATA, 1);
    let (_, before) = kind_of(0);
    let (_, second) = pool(DATA, 4096);
    same!((kind_of(second).0, kind_of(0).1), (Some(DATA), before));
    same!(call!(free_pool(second)), Status::SUCCESS);
    same!(call!(free_pool(first)), Status::SUCCESS);
    same!(kind_of(0).1, before);

    let mut buffer = [0_u64; 8];
    let (mut size, mut key, mut step, mut version) = (64_u64, 0_u64, 0_u64, 0_u32);
    let (s, k, d, v) = (
        at(&raw mut size),
        at(&raw mut key),
        at(&raw mut step),
        at(&raw mut version),
    );
    // Without room for the map, only the size and the layout are given.
    same!(
        call!(get_memory_map(s, at(buffer.as_mut_ptr()), k, d, v)),
        Status::BUFFER_TOO_SMALL
    );
    same!((size > 64, size % 40, step, version), (true, 0, 40, 1));
    same!(buffer, [0; 8]);
    write(s, 0_u64);
    same!(
        call!(get_memory_map(s, 0, 0, d, 0)),
        Status::BUFFER_TOO_SMALL
    );
    let b = at(buffer.as_mut_ptr());
    for (s, b, k, d, v) in [
        (0, b, k, d, v),
        (s, 0, k, d, v),
        (s, NOWHERE, k, d, v),
        (s, b, NOWHERE, d, v),
        (s, b, k, 0, v),
        (s, b, k, d, NOWHERE),
    ] {
        write(at(&raw mut size), 8192_u64);
        same!(
            call!(get_memory_map(s, b, k, d, v)),
            Status::INVALID_PARAMETER
        );
    }
}

fn wrong() {
    let bad = Status::INVALID_PARAMETER;
    same!(pages(3, DATA, 1, 0).0, bad);
    same!(pages(ANY, FREE, 1, 0).0, bad);
    same!(pages(ANY, 14, 1, 0).0, bad);
    same!(pages(ANY, 0x6fff_ffff, 1, 0).0, bad);
    same!(pages(ANY, DATA, u64::MAX, 0).0, Status::OUT_OF_RESOURCES);
    same!(pages(THERE, DATA, 1, 0x8_0000_1000).0, Status::NOT_FOUND);
    // Places that cannot take the answer. Nothing is allocated.
    let key = kind_of(0).1;
    for place in [0, NOWHERE, at(&LOADED_IMAGE), u64::MAX, console()] {
        same!(call!(allocate_pages(ANY, DATA, 1, place)), bad);
        same!(call!(allocate_pool(DATA, 1, place)), bad);
    }
    same!(kind_of(0).1, key);
    same!(pool(FREE, 1).0, bad);
    same!(pool(DATA, u64::MAX).0, Status::OUT_OF_RESOURCES);
    same!(call!(free_pages(1, 1)), bad);
    same!(call!(free_pages(NOWHERE, 1)), Status::NOT_FOUND);
    same!(call!(free_pages(0, u64::MAX)).is_error(), true);
    same!(call!(free_pool(0)), bad);
    same!(call!(free_pool(at(&key))), bad);
    // This program's own memory is given back by the firmware alone, but UEFI lets a program
    // give back any pages, so only a pool call can be refused.
    same!(
        call!(free_pool(
            crate::guest::system().boot_services.saturating_add(8)
        )),
        bad
    );
    // The firmware's image is that of this program's parent. Its code, its constants and its
    // stack can be read. Its own data, page tables among it, can be neither read nor written.
    let firmware = image(image(handle()).parent);
    let mut sum = 0_u32;
    let mut read = |page| call!(calculate_crc32(page, 8, at(&raw mut sum)));
    same!(read(firmware.base), Status::SUCCESS);
    let mut refused = 0_u64;
    for page in (firmware.base..firmware.base + firmware.size).step_by(PAGE as usize) {
        if read(page) == bad && call!(allocate_pool(DATA, 1, page)) == bad {
            refused += 1;
        }
    }
    // The page tables alone take 128 pages.
    same!(refused > 128, true);
}

/// The `EFI_LOADED_IMAGE_PROTOCOL` of an image.
fn image(of: Handle) -> LoadedImage {
    let mut own = 0;
    let found = call!(handle_protocol(of, at(&LOADED_IMAGE), at(&raw mut own)));
    same!(found, Status::SUCCESS);
    read(own)
}

/// Memory that is asked for as code can be written and then run (decision D8).
fn code() {
    for kind in [CODE, BOOT_CODE] {
        let (status, start) = pages(ANY, kind, 2, 0);
        same!(
            (status, run(start.saturating_add(PAGE))),
            (Status::SUCCESS, 42)
        );
        same!(call!(free_pages(start, 2)), Status::SUCCESS);
        let (status, block) = pool(kind, 5000);
        same!(
            (status, run(block.saturating_add(PAGE))),
            (Status::SUCCESS, 42)
        );
        same!(call!(free_pool(block)), Status::SUCCESS);
    }
    // One page of three goes first, and then what is around it.
    let (_, start) = pages(ANY, CODE, 3, 0);
    same!(
        call!(free_pages(start.saturating_add(PAGE), 1)),
        Status::SUCCESS
    );
    same!(run(start.saturating_add(2 * PAGE)), 42);
    same!(call!(free_pages(start, 1)), Status::SUCCESS);
    same!(
        call!(free_pages(start.saturating_add(2 * PAGE), 1)),
        Status::SUCCESS
    );
    // 4 MiB hold a whole entry of 2 MiB, which one page in it divides. However often that is
    // done, the page tables do not run out.
    const PAGES: u64 = 1024;
    let mut good = 0;
    for _ in 0..150 {
        let (status, start) = pages(ANY, CODE, PAGES, 0);
        let middle = start.saturating_add(PAGES / 2 * PAGE);
        let after = middle.saturating_add(PAGE);
        let gone = [
            call!(free_pages(middle, 1)),
            call!(free_pages(start, PAGES / 2)),
            call!(free_pages(after, PAGES / 2 - 1)),
        ];
        good += u32::from(status == Status::SUCCESS && gone == [Status::SUCCESS; 3]);
    }
    same!(good, 150);
}

/// What the device tree's reservation block names is shown as boot services data, and no program
/// gets any of it: not by asking for it, and not by asking for all memory there is.
pub(crate) fn set_aside() -> Status {
    let tree = find(DEVICE_TREE_TABLE).unwrap_or(0);
    let number = |place: Address| u64::from_be(read(place));
    let mut entry = tree.saturating_add(u32::from_be(read(tree.saturating_add(16))).into());
    let mut ranges = [(0, 0); 4];
    for range in &mut ranges {
        *range = (number(entry), number(entry.saturating_add(8)));
        if *range == (0, 0) {
            break;
        }
        entry = entry.saturating_add(16);
    }
    same!(ranges[0].1 != 0, true);
    let ranges = || ranges.iter().filter(|range| range.1 != 0);
    for &(start, length) in ranges() {
        for page in (start..start + length).step_by(PAGE as usize) {
            let answer = (kind_of(page).0, pages(THERE, DATA, 1, page).0);
            if answer != (Some(BOOT_DATA), Status::NOT_FOUND) {
                same!((page, answer.0), (0, Some(BOOT_DATA)));
            }
        }
    }
    let mut count = 1 << 20;
    while count != 0 {
        let (status, start) = pages(ANY, DATA, count, 0);
        if status != Status::SUCCESS {
            count /= 2;
            continue;
        }
        let end = start.saturating_add(count * PAGE);
        let apart = |&(from, length): &(u64, u64)| end <= from || from + length <= start;
        same!(ranges().all(apart), true);
    }
    same!(pages(ANY, DATA, 1, 0).0, Status::OUT_OF_RESOURCES);
    conclude("memory that is set aside")
}

/// Stores a function that gives 42, and calls it.
pub(crate) fn run(place: Address) -> u64 {
    write::<[u32; 2]>(place, [0xd280_0540, 0xd65f_03c0]);
    let answer: u64;
    // SAFETY: the two instructions are there, and the caches are told about them.
    unsafe {
        asm!("dc cvau, {0}", "dsb ish", "ic ivau, {0}", "dsb ish", "isb", "blr {0}",
            in(reg) place, out("x0") answer, clobber_abi("C"));
    }
    answer
}
