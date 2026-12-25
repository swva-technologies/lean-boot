// SPDX-License-Identifier: MIT
//! The runtime services after an operating system has taken over: all memory of the boot services
//! is overwritten, the page tables are this program's, and the runtime part is to be found at new
//! addresses and at no old one.

use core::arch::{asm, naked_asm};
use core::fmt::Write;
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

use lean_boot_uefi::protocols::MEMORY_ATTRIBUTES_TABLE;
use lean_boot_uefi::tables::{MemoryAttributes, RuntimeServices, SystemTable};
use lean_boot_uefi::{Address, Status};

use crate::guest::{
    Console, at, call, conclude, handle, move_system, read, run, runtime, same, system, system_at,
    write,
};
use crate::leave::checksum;
use crate::memory::{map, pages};
use crate::tables::find;
use crate::variables::{BOOT, BOTH, OURS, get, set, walk};

const PAGE: u64 = 4096;
/// The bytes that an entry of the second level maps.
const LARGE: u64 = 1 << 21;
/// The bytes that an entry of the first level maps, and the RAM.
const HUGE: u64 = 1 << 30;
/// Where the runtime part goes.
const NEW: Address = 0x50_0001_0000;
const DONE: Status = Status::SUCCESS;
const RUNTIME: u64 = 1 << 63;
const READ_ONLY: u64 = 0x2_0000;
const NO_CODE: u64 = 0x4000;

/// The first page tables that this makes, and the address of the runtime part.
static TABLES: AtomicU64 = AtomicU64::new(0);
static PART: AtomicU64 = AtomicU64::new(0);
/// The ranges to overwrite, as starts and numbers of pages. A 0 ends them.
static RANGES: [[AtomicU64; 2]; 100] = [const { [const { AtomicU64::new(0) }; 2] }; 100];

pub(crate) fn test() -> Status {
    same!(set("Stays", &OURS, BOTH, b"from boot"), DONE);
    same!(set("Goes", &OURS, BOOT, b"abc"), DONE);
    let (_, tables) = pages(0, 2, 6, 0);
    let (_, stack) = pages(0, 2, 16, 0);
    TABLES.store(tables, Relaxed);
    let old = system_at();
    // Nothing moves before the end of boot services.
    same!(
        run!(set_virtual_address_map(40, 40, 1, tables)),
        Status::UNSUPPORTED
    );
    let mut all = [[0_u64; 5]; 100];
    let mut count = 0;
    for _ in 0..4 {
        let (_, key) = map(|entries| {
            count = entries.len();
            for (to, from) in all.iter_mut().zip(entries) {
                *to = *from;
            }
        });
        if call!(exit_boot_services(handle(), key)) == DONE {
            break;
        }
    }
    same!(system().boot_services, 0);
    let mut stays = all.iter_mut().filter(|entry| entry[4] & RUNTIME != 0);
    let part = stays.next().map_or(0, |entry| {
        entry[2] = NEW;
        PART.store(entry[1], Relaxed);
        entry[1]
    });
    same!((part % 0x1_0000, stays.next().is_none()), (0, true));
    attributes(part);
    // Maps that make no sense, or do not say where the part goes.
    let place = at(all.as_ptr());
    let bad = Status::INVALID_PARAMETER;
    let size = 40 * count as u64;
    for (size, each, version, map, said) in [
        (size, 39, 1, place, bad),
        (size, 40, 2, place, bad),
        (39, 40, 1, place, bad),
        (size, 40, 1, 0, bad),
        (40, 40, 1, place, Status::NO_MAPPING),
    ] {
        same!(
            run!(set_virtual_address_map(size, each, version, map)),
            said
        );
    }
    same!(system_at(), old);
    same!(run!(set_virtual_address_map(size, 40, 1, place)), DONE);
    // The table itself says that it has moved.
    let own = read::<SystemTable>(old);
    for address in [
        own.runtime_services,
        own.configuration_tables,
        own.firmware_vendor,
    ] {
        same!((NEW..NEW + 48 * PAGE).contains(&address), true);
    }
    move_system(old - part + NEW);
    let ranges = all
        .iter()
        .filter(|entry| matches!(entry[0] as u32, 3 | 4 | 7));
    for (to, from) in RANGES.iter().zip(ranges) {
        to[0].store(from[1], Relaxed);
        to[1].store(from[3], Relaxed);
    }
    fill_tables(tables, part);
    onto(stack + 16 * PAGE)
}

/// What the table of memory attributes says of the part: its code cannot be written, and its data
/// cannot be run.
fn attributes(part: Address) {
    let table = find(MEMORY_ATTRIBUTES_TABLE).unwrap_or(0);
    let head: MemoryAttributes = read(table);
    same!(
        (head.version, head.count, head.each, head.flags),
        (1, 2, 40, 0)
    );
    same!(
        read::<[u64; 5]>(table + 16),
        [5, part, 0, 16, RUNTIME | READ_ONLY]
    );
    same!(
        read::<[u64; 5]>(table + 56),
        [5, part + 16 * PAGE, 0, 32, RUNTIME | NO_CODE]
    );
}

/// Goes on in [`after`], on another stack.
#[unsafe(naked)]
extern "C" fn onto(stack: Address) -> ! {
    naked_asm!("mov sp, x0", "mov x29, xzr", "mov x30, xzr", "b {}", sym after)
}

/// Makes page tables: the devices, the RAM without the part, and the part at its new address, with
/// the rights that the table of attributes gives.
fn fill_tables(tables: Address, part: Address) {
    let table = |i: u64| tables + i * PAGE;
    for i in 0..6 * 512 {
        write(tables + 8 * i, 0_u64);
    }
    // Normal memory that is shared, and has been accessed. `MAIR` has devices as its number 1.
    let memory = 1 << 10 | 3 << 8;
    let no_code = 1 << 53 | 1 << 54;
    write(table(0), 1 << 10 | no_code | 1 << 2 | 1);
    let ram = HUGE;
    write(table(0) + 8, table(1) | 3);
    let first = (part - ram) / LARGE;
    for i in 0..512 {
        let start = ram + i * LARGE;
        let entry = if i == first || i == first + 1 {
            let inner = table(2 + i - first);
            for j in 0..512 {
                let page = start + j * PAGE;
                let there = !(part..part + 48 * PAGE).contains(&page);
                write(inner + 8 * j, if there { page | memory | 3 } else { 0 });
            }
            inner | 3
        } else {
            start | memory | 1
        };
        write(table(1) + 8 * i, entry);
    }
    write(table(0) + 8 * (NEW / HUGE), table(4) | 3);
    write(table(4) + 8 * (NEW % HUGE / LARGE), table(5) | 3);
    for i in 0..48 {
        // The code can only be read.
        let rights = if i < 16 { 1 << 7 } else { no_code };
        let entry = (part + i * PAGE) | memory | rights | 3;
        write(table(5) + 8 * (NEW % LARGE / PAGE + i), entry);
    }
}

/// Turns the new page tables on.
fn switch(tables: Address) {
    // 39 bits of addresses from the first table, which processors can read by their caches, and
    // none from the second.
    let control: u64 = 25 | 1 << 8 | 1 << 10 | 3 << 12 | 1 << 23 | 2 << 32;
    // SAFETY: the new tables map this code, its stack and its data where they are.
    unsafe {
        asm!(
            "msr daifset, #15",
            "dsb sy",
            "mrs {old}, sctlr_el1",
            // Without translation, and without the rule that what can be written cannot be run.
            "bic {old}, {old}, #1",
            "bic {old}, {old}, #(1 << 19)",
            "msr sctlr_el1, {old}",
            "isb",
            "msr mair_el1, {kinds}",
            "msr tcr_el1, {control}",
            "msr ttbr0_el1, {tables}",
            "isb",
            "tlbi vmalle1",
            "dsb sy",
            "isb",
            "orr {old}, {old}, #1",
            "msr sctlr_el1, {old}",
            "isb",
            old = out(reg) _,
            kinds = in(reg) 0xff_u64,
            control = in(reg) control,
            tables = in(reg) tables,
        );
    }
}

/// Whether an address can be read.
fn there(address: Address) -> bool {
    let answer: u64;
    // SAFETY: only asks the processor.
    unsafe { asm!("at s1e1r, {}", "isb", "mrs {}, par_el1", in(reg) address, out(reg) answer) };
    answer & 1 == 0
}

/// Whether an address can be written.
fn writable(address: Address) -> bool {
    let answer: u64;
    // SAFETY: as above.
    unsafe { asm!("at s1e1w, {}", "isb", "mrs {}, par_el1", in(reg) address, out(reg) answer) };
    answer & 1 == 0
}

/// The rest, as an operating system.
extern "C" fn after() -> ! {
    switch(TABLES.load(Relaxed));
    let mut filled = 0;
    for range in &RANGES {
        let (start, count) = (range[0].load(Relaxed), range[1].load(Relaxed));
        filled += count;
        for i in 0..count * PAGE / 16 {
            write(start + 16 * i, [0xdead_dead_dead_dead_u64; 2]);
        }
    }
    let _ = writeln!(Console, "overwrote {filled} pages");
    let part = PART.load(Relaxed);
    same!((there(part), there(part + 40 * PAGE)), (false, false));
    same!(
        (there(NEW), writable(NEW), writable(NEW + 16 * PAGE)),
        (true, false, true)
    );

    let table = system();
    same!(table.header.signature, SystemTable::SIGNATURE);
    same!(checksum(system_at(), 120), table.header.crc32);
    same!(
        checksum(table.runtime_services, 136),
        runtime().header.crc32
    );
    same!(runtime().header.signature, RuntimeServices::SIGNATURE);
    same!(read::<u16>(table.firmware_vendor), u16::from(b'l'));
    same!((table.boot_services, table.configuration_count), (0, 3));
    // These are addresses of memory that has none for the runtime.
    same!(find(MEMORY_ATTRIBUTES_TABLE).is_some(), true);

    same!(get::<9>("Stays", &OURS), (DONE, BOTH, 9, *b"from boot"));
    same!(get::<4>("Stays", &OURS).0, Status::BUFFER_TOO_SMALL);
    same!(get::<4>("Goes", &OURS).0, Status::NOT_FOUND);
    same!(walk().1, 1);
    let mut places = [0_u64; 3];
    let start = at(places.as_mut_ptr());
    same!(
        run!(query_variable_info(BOTH, start, start + 8, start + 16)),
        DONE
    );
    same!(places[0] > places[1], true);
    same!(
        run!(query_variable_info(BOOT, start, start + 8, start + 16)),
        Status::INVALID_PARAMETER
    );
    let refused = Status::UNSUPPORTED;
    same!(set("Stays", &OURS, BOTH, b"later"), refused);
    same!(set("Stays", &OURS, 0, b""), refused);
    same!(get::<9>("Stays", &OURS), (DONE, BOTH, 9, *b"from boot"));
    same!(run!(get_time(start, 0)), refused);
    same!(run!(set_time(start)), refused);
    same!(run!(set_virtual_address_map(40, 40, 1, start)), refused);
    same!(run!(convert_pointer(0, start)), refused);
    same!(run!(update_capsule(0, 0, 0)), refused);
    let _ = conclude("new addresses");
    // SAFETY: turns the machine off.
    unsafe { (runtime().reset_system)(2, DONE, 0, 0) };
    loop {
        core::hint::spin_loop();
    }
}
