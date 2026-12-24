// SPDX-License-Identifier: MIT
//! Startup: the image header, relocation, the stack, the exception vectors, and power-off.

#![allow(unsafe_code)]

use core::arch::{asm, global_asm};
use core::fmt::Write;
use core::ops::Range;
use core::panic::PanicInfo;
use core::sync::atomic::{AtomicBool, AtomicU8, Ordering};

use lean_boot::fault::Frame;
use lean_boot::memory::{self, Services};
use lean_boot::plan::{self, Image, Problem};
use lean_boot::tables::{Table, Tables};
use lean_boot_tree::{Findings, Kind};

use crate::pages;
use crate::registers::Console;

/// Findings there is room for. QEMU's `virt` board has 39.
const FINDINGS: usize = 256;
/// Tables there are. Each end of a range of memory needs at most two.
const TABLES: usize = 64;

// The image header is that of Linux's arm64 `Image`. Its flags say little-endian, 4 KiB
// pages, and any base that is a multiple of 2 MiB.
//
// The MMU is off, so all of this uses aligned accesses, which bypass the data cache. The
// lines the caches hold of the image are written back and dropped before the first store,
// so that none can be written over it later.
global_asm!(
    ".section .text.head, \"ax\"",
    ".global head",
    "head:",
    "b entry",
    ".long 0",
    ".quad 0",
    ".quad image_size",
    ".quad 0xa",
    ".quad 0, 0, 0",
    ".ascii \"ARM\\x64\"",
    ".long 0",
    "entry:",
    "msr daifset, #15",
    "mrs x9, CurrentEL",
    "cmp x9, #4",
    "b.ne halt",
    "movz x9, #0x30d0, lsl #16",
    "movk x9, #0x0800",
    "msr sctlr_el1, x9",
    "msr spsel, #1",
    "isb",
    // x0 is the device tree and x1 is kept for the tests.
    "adrp x20, image_start",
    "adrp x21, image_end",
    "mrs x9, ctr_el0",
    "ubfx x9, x9, #16, #4",
    "mov x10, #4",
    "lsl x10, x10, x9",
    "mov x11, x20",
    "1:",
    "dc civac, x11",
    "add x11, x11, x10",
    "cmp x11, x21",
    "b.lo 1b",
    "dsb sy",
    // Each relocation adds the address of the image to a word: `R_AARCH64_RELATIVE`.
    "adrp x9, relocations_start",
    "add x9, x9, :lo12:relocations_start",
    "adrp x10, relocations_end",
    "add x10, x10, :lo12:relocations_end",
    "2:",
    "cmp x9, x10",
    "b.hs 3f",
    "ldp x11, x12, [x9]",
    "ldr x13, [x9, #16]",
    "add x9, x9, #24",
    "cmp x12, #1027",
    "b.ne halt",
    "add x13, x13, x20",
    "str x13, [x20, x11]",
    "b 2b",
    "3:",
    "adrp x9, zero_start",
    "add x9, x9, :lo12:zero_start",
    "adrp x10, zero_end",
    "add x10, x10, :lo12:zero_end",
    "4:",
    "cmp x9, x10",
    "b.hs 5f",
    "stp xzr, xzr, [x9], #16",
    "b 4b",
    "5:",
    "adrp x9, stack_end",
    "mov sp, x9",
    "adrp x9, vectors",
    "add x9, x9, :lo12:vectors",
    "msr vbar_el1, x9",
    "isb",
    "mov x29, xzr",
    "mov x30, xzr",
    "b {begin}",
    "halt:",
    "wfi",
    "b halt",
    begin = sym begin,
);

// The vectors. Until something is started that takes interrupts, every exception is a
// fault that ends the firmware. A fault can come from a full stack, so it gets one of its
// own, and the two scratch registers go where nothing else is kept.
global_asm!(
    ".section .text.vectors, \"ax\"",
    ".balign 2048",
    "vectors:",
    ".irp n, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15",
    ".balign 128",
    "msr tpidr_el1, x0",
    "msr tpidrro_el0, x1",
    "mov x1, #\\n",
    "b save",
    ".endr",
    ".balign 128",
    "save:",
    "adrp x0, fault_stack_end",
    "sub x0, x0, #{size}",
    "stp x2, x3, [x0, #16]",
    "stp x4, x5, [x0, #32]",
    "stp x6, x7, [x0, #48]",
    "stp x8, x9, [x0, #64]",
    "stp x10, x11, [x0, #80]",
    "stp x12, x13, [x0, #96]",
    "stp x14, x15, [x0, #112]",
    "stp x16, x17, [x0, #128]",
    "stp x18, x19, [x0, #144]",
    "stp x20, x21, [x0, #160]",
    "stp x22, x23, [x0, #176]",
    "stp x24, x25, [x0, #192]",
    "stp x26, x27, [x0, #208]",
    "stp x28, x29, [x0, #224]",
    "mrs x2, tpidr_el1",
    "mrs x3, tpidrro_el0",
    "stp x2, x3, [x0]",
    "mov x2, sp",
    "stp x30, x2, [x0, #240]",
    "mrs x2, elr_el1",
    "mrs x3, spsr_el1",
    "stp x2, x3, [x0, #256]",
    "mrs x2, esr_el1",
    "mrs x3, far_el1",
    "stp x2, x3, [x0, #272]",
    "adrp x2, image_start",
    "stp x1, x2, [x0, #288]",
    "mov sp, x0",
    "b {report}",
    size = const size_of::<Frame>(),
    report = sym report,
);

// SAFETY: the linker script defines these. Only their addresses are used.
unsafe extern "C" {
    static image_start: u8;
    static constants_start: u8;
    static data_start: u8;
    static guard_start: u8;
    static guard_end: u8;
    static image_end: u8;
}

/// How PSCI is called: 0 if nobody knows, 1 for `hvc`, 2 for `smc`.
static PSCI: AtomicU8 = AtomicU8::new(0);
/// Whether a fault is being reported.
static FAULTED: AtomicBool = AtomicBool::new(false);

/// What the firmware needs memory for and borrows for good.
struct Memory {
    /// For the device tree reader's answer.
    words: [u64; lean_boot_tree::words(FINDINGS)],
    /// For the memory map.
    map: [u64; memory::WORDS],
    /// For the page tables.
    tables: [Table; TABLES],
}

/// Where the parts of the running image are.
fn image() -> Image {
    /// The address of a symbol.
    macro_rules! at {
        ($symbol:ident) => {
            address(&raw const $symbol)
        };
    }
    Image {
        whole: at!(image_start)..at!(image_end),
        code: at!(image_start)..at!(constants_start),
        constants: at!(constants_start)..at!(data_start),
        guard: at!(guard_start)..at!(guard_end),
    }
}

/// An address as 64 bits, which all addresses here are.
fn address<T>(pointer: *const T) -> u64 {
    u64::try_from(pointer.addr()).unwrap_or(u64::MAX)
}

/// Where Rust begins, once, with the address of the device tree and what the tests ask for.
extern "C" fn begin(tree: *const u8, asked: u64) -> ! {
    static mut MEMORY: Memory = Memory {
        words: [0; _],
        map: [0; _],
        tables: [const { Table::EMPTY }; TABLES],
    };
    let memory = &raw mut MEMORY;
    // SAFETY: `begin` is entered once, so this is the only reference there ever is.
    let memory = unsafe { &mut *memory };
    // SAFETY: by the boot protocol, `x0` holds the address of a device tree, and nothing
    // changes it while the firmware runs. If it does not look like one, it is not read on.
    let done = match unsafe { find_tree(tree) } {
        Some(tree) => boot(tree, memory, asked),
        None => Err(Problem::NoTree),
    };
    let _ = match done {
        Ok(()) => writeln!(Console, "nothing to boot"),
        Err(problem) => writeln!(Console, "cannot start: {problem}"),
    };
    power_off()
}

/// The bytes of the device tree at an address, if there is one.
///
/// # Safety
///
/// Eight bytes can be read at the address, if it is a multiple of 8 and not 0. If they begin
/// a device tree, all of it is there and does not change.
unsafe fn find_tree(tree: *const u8) -> Option<&'static [u8]> {
    if tree.is_null() || !tree.addr().is_multiple_of(8) {
        return None;
    }
    // SAFETY: the caller's promise.
    let first = unsafe { tree.cast::<[u8; 8]>().read() };
    let size = lean_boot_tree::size(first)?;
    tree.addr().checked_add(size)?;
    // SAFETY: the caller's promise. The size is at most 2 MiB.
    Some(unsafe { core::slice::from_raw_parts(tree, size) })
}

/// Reads the device tree, finds the console, turns the page tables on, and sets up the
/// memory map.
fn boot(tree: &'static [u8], memory: &'static mut Memory, asked: u64) -> Result<(), Problem> {
    let image = image();
    let findings = lean_boot_tree::read(tree, &mut memory.words).map_err(Problem::Tree)?;
    if let Some(psci) = findings.of(Kind::Psci).next() {
        PSCI.store(if psci.flag { 2 } else { 1 }, Ordering::Relaxed);
    }
    Console::start(&findings, &image);
    let start = address(tree.as_ptr());
    let place = start..start.saturating_add(u64::try_from(tree.len()).unwrap_or(u64::MAX));
    describe(&findings, &place, &image);

    let base = address(memory.tables.as_ptr());
    let mut tables = Tables::new(&mut memory.tables, base)?;
    plan::map(&mut tables, &findings, &place, &image)?;
    if let Some(registers) = plan::console(&findings, &image) {
        plan::map_device(&mut tables, &registers)?;
    }
    // SAFETY: `plan::map` has checked that the image and the device tree are in RAM, and
    // mapped both: code to execute, constants to read, and the rest, stack and borrowed
    // memory included, as data. The tables live in memory borrowed for good.
    unsafe { pages::turn_on(&tables, &image) };
    let _ = writeln!(
        Console,
        "page tables on, {} of {TABLES} used",
        tables.used()
    );
    let mut map = memory::set_up(&mut memory.map, &findings, &place, &image)?;
    let _ = memory::describe(&mut map, &mut Console);
    let mut services = Services::new(map);
    #[cfg(feature = "planted-faults")]
    {
        planted::exit(&mut services);
        planted::cause(asked, &tables, &image);
    }
    #[cfg(not(feature = "planted-faults"))]
    let _ = (asked, &mut services);
    Ok(())
}

/// Says what was found.
fn describe(findings: &Findings<'_>, tree: &Range<u64>, image: &Image) {
    let _ = writeln!(
        Console,
        "lean-boot {} at {:#x}, {} KiB\ndevice tree at {:#x}, {} findings",
        env!("CARGO_PKG_VERSION"),
        image.whole.start,
        image.whole.end.wrapping_sub(image.whole.start) >> 10,
        tree.start,
        findings.count(),
    );
    for f in findings.iter() {
        let _ = write!(Console, "  {:?} {:#x} +{:#x}", f.kind, f.start, f.length);
        if f.interrupt != 0 {
            let _ = write!(Console, " interrupt {}", f.interrupt);
        }
        let _ = writeln!(Console);
    }
}

/// Turns the machine off, or stops for good if nobody knows how.
fn power_off() -> ! {
    /// `SYSTEM_OFF`.
    const SYSTEM_OFF: u64 = 0x8400_0008;
    // SAFETY: the call ends the machine and touches none of its memory.
    unsafe {
        match PSCI.load(Ordering::Relaxed) {
            1 => asm!("hvc #0", inout("x0") SYSTEM_OFF => _, clobber_abi("C")),
            2 => asm!("smc #0", inout("x0") SYSTEM_OFF => _, clobber_abi("C")),
            _ => {}
        }
    }
    loop {
        // SAFETY: waits, with every interrupt masked.
        unsafe { asm!("wfi", options(nomem, nostack, preserves_flags)) };
    }
}

/// Reports a fault and turns the machine off. A fault in here is not reported.
extern "C" fn report(frame: &Frame) -> ! {
    if !FAULTED.load(Ordering::Relaxed) {
        FAULTED.store(true, Ordering::Relaxed);
        let _ = writeln!(Console, "{frame}");
    }
    power_off()
}

#[panic_handler]
fn panic(info: &PanicInfo<'_>) -> ! {
    if !FAULTED.load(Ordering::Relaxed) {
        FAULTED.store(true, Ordering::Relaxed);
        let _ = writeln!(Console, "{info}");
    }
    power_off()
}

/// Faults the tests ask for, to see that each is caught and reported.
#[cfg(feature = "planted-faults")]
mod planted {
    use super::*;
    use lean_boot::memory::Status;
    use lean_boot_memory::{Kind, Place};

    /// Tries to end boot services with an old map key, and then with the right one.
    pub(super) fn exit(services: &mut Services<'_, { memory::WORDS }>) {
        let said = match rehearse(services) {
            Ok(()) => "an old map key changes nothing, and the right one ends boot services",
            Err(_) => "boot services do not end as they should",
        };
        let _ = writeln!(Console, "{said}");
    }

    /// Does so, or gives the status that was not expected.
    fn rehearse(services: &mut Services<'_, { memory::WORDS }>) -> Result<(), Status> {
        let map = |services: &mut Services<'_, { memory::WORDS }>| {
            let mut buffer = [0; 4096];
            let (status, info) = services.get_memory_map(&mut buffer);
            (status, info, buffer)
        };
        let (_, old, _) = map(services);
        let at = services.allocate_pages(Place::ANY, Kind::LOADER_DATA, 2)?;
        // SAFETY: the page is free RAM that was just given to this function.
        unsafe { store(at) };
        let before = map(services);
        let refused = services.exit_boot_services(old.key);
        if refused != Err(Status::INVALID_PARAMETER) || map(services) != before {
            return Err(before.0);
        }
        services.free_pages(at, 2)?;
        let (_, now, _) = map(services);
        services.exit_boot_services(now.key)
    }

    /// Checks the page tables, then causes the fault of this number. 0 causes none, and
    /// the address of a page is one to store to, which may or may not fault.
    pub(super) fn cause(asked: u64, tables: &Tables<'_>, image: &Image) {
        let _ = match pages::check::agrees(tables, image.whole.clone()) {
            Some(pages) => writeln!(Console, "the processor agrees on {pages} pages"),
            None => writeln!(Console, "the processor does not agree with the tables"),
        };
        let _ = writeln!(Console, "planted fault {asked}");
        // SAFETY: each of the numbered accesses faults, and no code runs after it. An
        // address is one the test has chosen, that nothing uses.
        unsafe {
            match asked {
                1 => store(image.code.start),
                2 => asm!("br {}", in(reg) address(&raw const PSCI), options(noreturn)),
                3 => asm!("2: stp xzr, xzr, [sp, #-16]!", "b 2b", options(noreturn)),
                4 => store(0),
                5 => asm!("brk #0", options(noreturn)),
                6 => overflow(asked),
                7 => store(image.constants.start),
                0 => {}
                address => {
                    store(address);
                    let _ = writeln!(Console, "stored");
                }
            }
        }
    }

    /// Stores to an address.
    ///
    /// # Safety
    ///
    /// The store faults, or nothing uses the address.
    unsafe fn store(address: u64) {
        // SAFETY: the caller's promise.
        unsafe { asm!("str xzr, [{}]", in(reg) address, options(nostack, preserves_flags)) };
    }

    /// Panics, as any sum that is too large does.
    #[allow(clippy::arithmetic_side_effects)]
    fn overflow(asked: u64) {
        let sum = core::hint::black_box(u64::MAX) + asked;
        let _ = writeln!(Console, "{sum}");
    }
}
