// SPDX-License-Identifier: MIT
//! Startup: the image header, relocation, the stack, the exception vectors, and power-off.

#![allow(unsafe_code)]

use core::arch::{asm, global_asm};
use core::fmt::Write;
use core::ops::Range;
use core::panic::PanicInfo;
use core::sync::atomic::{AtomicBool, AtomicU8, Ordering};

use lean_boot::events::Events;
use lean_boot::fault::Frame;
use lean_boot::memory::{self, Services};
use lean_boot::opens::{Changes, Uses, Watches};
use lean_boot::plan::{self, Problem};
use lean_boot_blocks::HeapWords;
use lean_boot_handles::Table;
use lean_boot_mapping::{Firmware, PAGE, Tables, Words};
use lean_boot_memory::{Kind as Use, Place};
use lean_boot_tree::{Findings, Kind};
use lean_boot_uefi::{Status, tpl};

use crate::dates::Dates;
use crate::devices::{self, Devices};
use crate::filesystems::{Buffers, Volumes};
use crate::hii::Packages;
use crate::images::{self, Images};
use crate::pointers::Reach;
use crate::registers::{Console, Interrupts};
use crate::shared::Around;
use crate::state::{self, HANDLE_WORDS, LOADER_WORDS, State};
use crate::time::{self, Clock};
use crate::{
    collation, hii, kept, manager, pages, path_services, processor, runtime, secure_boot, system,
    terminal,
};

/// Findings there is room for. QEMU's `virt` board has 39.
const FINDINGS: usize = 256;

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

// The vectors. The sixth is that of interrupts. Every other exception is a fault that ends the
// firmware. A fault can come from a full stack, so it gets one of its own, and the two scratch
// registers go where nothing else is kept.
//
// An interrupt keeps all that the function it interrupts may use and that a call may change,
// on the stack it finds, because more interrupts can come before it is done.
global_asm!(
    ".section .text.vectors, \"ax\"",
    ".balign 2048",
    "vectors:",
    ".arch_extension fp",
    ".arch_extension simd",
    ".irp n, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15",
    ".balign 128",
    ".if \\n == 5",
    "sub sp, sp, #720",
    "b interrupt",
    ".else",
    "msr tpidr_el1, x0",
    "msr tpidrro_el0, x1",
    "mov x1, #\\n",
    "b save",
    ".endif",
    ".endr",
    ".balign 128",
    "interrupt:",
    "stp x0, x1, [sp]",
    "stp x2, x3, [sp, #16]",
    "stp x4, x5, [sp, #32]",
    "stp x6, x7, [sp, #48]",
    "stp x8, x9, [sp, #64]",
    "stp x10, x11, [sp, #80]",
    "stp x12, x13, [sp, #96]",
    "stp x14, x15, [sp, #112]",
    "stp x16, x17, [sp, #128]",
    "stp x18, x29, [sp, #144]",
    "mrs x0, elr_el1",
    "mrs x1, spsr_el1",
    "mrs x2, fpsr",
    "mrs x3, fpcr",
    "stp x30, x0, [sp, #160]",
    "stp x1, x2, [sp, #176]",
    "str x3, [sp, #192]",
    "add x4, sp, #208",
    "st1 {{v0.2d, v1.2d, v2.2d, v3.2d}}, [x4], #64",
    "st1 {{v4.2d, v5.2d, v6.2d, v7.2d}}, [x4], #64",
    "st1 {{v8.2d, v9.2d, v10.2d, v11.2d}}, [x4], #64",
    "st1 {{v12.2d, v13.2d, v14.2d, v15.2d}}, [x4], #64",
    "st1 {{v16.2d, v17.2d, v18.2d, v19.2d}}, [x4], #64",
    "st1 {{v20.2d, v21.2d, v22.2d, v23.2d}}, [x4], #64",
    "st1 {{v24.2d, v25.2d, v26.2d, v27.2d}}, [x4], #64",
    "st1 {{v28.2d, v29.2d, v30.2d, v31.2d}}, [x4]",
    "mov x29, sp",
    "bl {interrupted}",
    "add x4, sp, #208",
    "ld1 {{v0.2d, v1.2d, v2.2d, v3.2d}}, [x4], #64",
    "ld1 {{v4.2d, v5.2d, v6.2d, v7.2d}}, [x4], #64",
    "ld1 {{v8.2d, v9.2d, v10.2d, v11.2d}}, [x4], #64",
    "ld1 {{v12.2d, v13.2d, v14.2d, v15.2d}}, [x4], #64",
    "ld1 {{v16.2d, v17.2d, v18.2d, v19.2d}}, [x4], #64",
    "ld1 {{v20.2d, v21.2d, v22.2d, v23.2d}}, [x4], #64",
    "ld1 {{v24.2d, v25.2d, v26.2d, v27.2d}}, [x4], #64",
    "ld1 {{v28.2d, v29.2d, v30.2d, v31.2d}}, [x4]",
    "ldp x30, x0, [sp, #160]",
    "ldp x1, x2, [sp, #176]",
    "ldr x3, [sp, #192]",
    "msr elr_el1, x0",
    "msr spsr_el1, x1",
    "msr fpsr, x2",
    "msr fpcr, x3",
    "ldp x18, x29, [sp, #144]",
    "ldp x16, x17, [sp, #128]",
    "ldp x14, x15, [sp, #112]",
    "ldp x12, x13, [sp, #96]",
    "ldp x10, x11, [sp, #80]",
    "ldp x8, x9, [sp, #64]",
    "ldp x6, x7, [sp, #48]",
    "ldp x4, x5, [sp, #32]",
    "ldp x2, x3, [sp, #16]",
    "ldp x0, x1, [sp]",
    "add sp, sp, #720",
    "eret",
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
    interrupted = sym time::interrupted,
);

// The page that says which programs may start. In a released image it has its mark, by which the script finds
// it, and then only zeros. The compiler does not know what it holds.
global_asm!(
    ".section .allowed, \"a\"",
    ".ascii \"lean-boot allows\"",
    ".zero {rest}",
    rest = const secure_boot::PAGE_BYTES - 16,
);

// SAFETY: the linker script defines these. Only their addresses are used.
unsafe extern "C" {
    static image_start: u8;
    static constants_start: u8;
    static allowed_start: u8;
    static data_start: u8;
    static guard_start: u8;
    static guard_end: u8;
    static image_end: u8;
}

/// How PSCI is called: 0 if nobody knows, 1 for `hvc`, 2 for `smc`.
static PSCI: AtomicU8 = AtomicU8::new(0);
/// Whether a fault is being reported.
static FAULTED: AtomicBool = AtomicBool::new(false);

/// What the firmware needs memory for and borrows for good. All of it is zero at first, so it takes
/// no place in the image file. One other byte would bring in the whole of it.
struct Memory {
    /// For the device tree reader's answer.
    words: [u64; lean_boot_tree::words(FINDINGS)],
    /// For the memory map.
    map: [u64; memory::WORDS],
    /// For the small blocks of the pool.
    heaps: HeapWords,
    /// For the page tables.
    tables: Words,
    /// For the handles.
    handles: [u64; HANDLE_WORDS],
    /// For the program loader.
    loader: [u64; LOADER_WORDS],
    /// For the work with disks.
    buffers: Buffers,
    /// For the file with the signed list.
    signed: [u8; lean_boot_signed_list::MOST],
}

/// Where the parts of the running image are.
fn image() -> Firmware {
    /// The address of a symbol.
    macro_rules! at {
        ($symbol:ident) => {
            address(&raw const $symbol)
        };
    }
    Firmware {
        code: at!(image_start),
        constants: at!(constants_start),
        data: at!(data_start),
        guard: at!(guard_start),
        stack: at!(guard_end),
        end: at!(image_end),
    }
}

/// The address of the page that says which programs may start.
pub(crate) fn allowed() -> u64 {
    address(&raw const allowed_start)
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
        heaps: [[0; _]; _],
        tables: Words::EMPTY,
        handles: [0; _],
        loader: [0; _],
        buffers: Buffers::EMPTY,
        signed: [0; _],
    };
    static mut VOLUMES: Volumes = Volumes::new();
    let (memory, volumes) = (&raw mut MEMORY, &raw mut VOLUMES);
    // SAFETY: `begin` is entered once, so these are the only references there ever are.
    let (memory, volumes) = unsafe { (&mut *memory, &mut *volumes) };
    // SAFETY: by the boot protocol, `x0` holds the address of a device tree, and nothing
    // changes it while the firmware runs. If it does not look like one, it is not read on.
    let done = match unsafe { find_tree(tree) } {
        Some(tree) => boot(tree, memory, volumes, asked),
        None => Err(Problem::NoTree),
    };
    let _ = match done {
        Ok(()) => writeln!(Console, "nothing to boot"),
        Err(problem) => writeln!(Console, "cannot start: {problem}"),
    };
    if done.is_ok() {
        terminal::say_last("nothing to boot\r\n");
    }
    power(Power::Off)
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
fn boot(
    tree: &'static [u8],
    memory: &'static mut Memory,
    volumes: &'static mut Volumes,
    asked: u64,
) -> Result<(), Problem> {
    let image = image();
    let findings = lean_boot_tree::read(tree, &mut memory.words).map_err(Problem::Tree)?;
    if let Some(psci) = findings.of(Kind::Psci).next() {
        PSCI.store(if psci.flag { 2 } else { 1 }, Ordering::Relaxed);
    }
    let mut tables = Tables::new(&mut memory.tables, &image);
    let told = plan::tell(&mut tables, &findings);
    let console = plan::console(&mut tables, &findings);
    if let Some(found) = &console {
        // SAFETY: the device tree says that a PL011 is here, and the core that no RAM is.
        unsafe { Console::start(found) };
    }
    let start = address(tree.as_ptr());
    let place = start..start.saturating_add(u64::try_from(tree.len()).unwrap_or(u64::MAX));
    describe(&findings, &place, &image);

    told?;
    plan::place(&mut tables, &findings, &place)?;
    if let Some(found) = &console {
        plan::map_console(&mut tables, found)?;
    }
    let interrupts = plan::interrupts(&mut tables, &findings)?;
    let dates = Dates::find(&mut tables, &findings);
    // SAFETY: the core has found the image and the device tree in RAM, and mapped both: code
    // to execute, constants to read, and the rest, stack and borrowed memory included, as
    // data. That stays so whatever it is asked later. The tables live in memory borrowed for
    // good.
    unsafe { pages::turn_on(&tables, &image) };
    tables.go_live(pages::LIVE);
    let _ = writeln!(
        Console,
        "page tables on, {} of {} used",
        tables.used(),
        lean_boot_mapping::TABLES
    );
    let whole = image.whole();
    let around = Around {
        findings: &findings,
        tree: &place,
        image: &whole,
    };
    let own_pool = kept::pool_to_stay(&around);
    let mut map = memory::set_up(&mut memory.map, &findings, &place, &image, own_pool)?;
    let _ = memory::describe(&mut map, &mut Console);
    processor::allow_floating_point();
    // SAFETY: both sets of registers were just mapped as those of a device.
    let interrupts = unsafe { Interrupts::new(&interrupts) };
    let mut memory_services = Services::new(map, &mut memory.heaps);
    if let Some((start, length)) = own_pool {
        let (place, pages) = (Place::exactly(start), length.div_ceil(PAGE));
        let stays = memory_services.allocate_pages(place, Use::RUNTIME_DATA, pages);
        stays.map_err(full)?;
    }
    // The stack is not among what programs may not name, since they run on it.
    let mut reach = Reach::new(tables, image.data..image.stack);
    let (system, own) = runtime::load(&mut memory_services, &mut reach).map_err(full)?;
    state::begin(State {
        memory: memory_services,
        told: 0,
        reach,
        handles: Table::new(&mut memory.handles),
        uses: Uses::new(),
        watches: Watches::new(),
        changes: Changes::new(),
        events: Events::new(),
        clock: Clock::start(interrupts),
        devices: Devices::new(),
        volumes,
        buffers: &mut memory.buffers,
        packages: Packages::new(),
        images: Images::new(),
        signed: &[],
        loader: &mut memory.loader,
        own,
        kept: None,
        dates,
        memory_attributes: 0,
        system,
        leaving: false,
        ended: false,
    });
    state::with(|s| {
        system::make(s, tree)?;
        images::name_firmware(s, &whole)?;
        path_services::make(s)?;
        collation::make(s)?;
        hii::make(s)?;
        devices::start(s, &around)?;
        secure_boot::find(s, &mut memory.signed)?;
        kept::start(s, &around, own_pool)
    })
    .map_err(full)?;
    time::return_to(tpl::APPLICATION);
    #[cfg(feature = "planted-faults")]
    planted::run(asked, &image, console);
    #[cfg(not(feature = "planted-faults"))]
    let _ = asked;
    manager::run();
    Ok(())
}

/// The problem when there is no memory for what the firmware needs at the start.
const fn full(_: Status) -> Problem {
    Problem::Memory(lean_boot_memory::Refusal::OutOfResources)
}

/// How PSCI is called, as the runtime part has it.
pub(crate) fn psci() -> u64 {
    PSCI.load(Ordering::Relaxed).into()
}

/// Says what was found.
fn describe(findings: &Findings<'_>, tree: &Range<u64>, image: &Firmware) {
    let _ = writeln!(
        Console,
        "lean-boot {} at {:#x}, {} KiB\ndevice tree at {:#x}, {} findings",
        env!("CARGO_PKG_VERSION"),
        image.code,
        image.end.wrapping_sub(image.code) >> 10,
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

/// How the machine ends.
#[derive(Clone, Copy)]
pub(crate) enum Power {
    /// It is turned off.
    Off,
    /// It starts again.
    Reset,
}

/// Turns the machine off or restarts it, or stops for good if nobody knows how.
pub(crate) fn power(how: Power) -> ! {
    let call: u64 = match how {
        // `SYSTEM_OFF` and `SYSTEM_RESET`.
        Power::Off => 0x8400_0008,
        Power::Reset => 0x8400_0009,
    };
    processor::mask();
    // SAFETY: the call ends the machine and touches none of its memory.
    unsafe {
        match PSCI.load(Ordering::Relaxed) {
            1 => asm!("hvc #0", inout("x0") call => _, clobber_abi("C")),
            2 => asm!("smc #0", inout("x0") call => _, clobber_abi("C")),
            _ => {}
        }
    }
    loop {
        processor::sleep();
    }
}

/// Says why the firmware cannot go on, and turns the machine off.
pub(crate) fn stop(why: &str) -> ! {
    let _ = writeln!(Console, "stopped: {why}");
    power(Power::Off)
}

/// Reports a fault and turns the machine off. A fault in here is not reported.
extern "C" fn report(frame: &Frame) -> ! {
    if !FAULTED.load(Ordering::Relaxed) {
        FAULTED.store(true, Ordering::Relaxed);
        let _ = writeln!(Console, "{frame}");
    }
    power(Power::Off)
}

#[panic_handler]
fn panic(info: &PanicInfo<'_>) -> ! {
    if !FAULTED.load(Ordering::Relaxed) {
        FAULTED.store(true, Ordering::Relaxed);
        let _ = writeln!(Console, "{info}");
    }
    power(Power::Off)
}

/// Faults the tests ask for, to see that each is caught and reported.
#[cfg(feature = "planted-faults")]
mod planted {
    use super::*;
    use lean_boot_mapping::PAGE;
    use lean_boot_memory::{Kind, Place};
    use lean_boot_tree::Finding;
    use lean_boot_uefi::Address;
    use lean_boot_uefi::protocols::{LOADED_IMAGE, LoadedImage};

    /// Runs the program that the tests have put into memory, or causes the fault they ask for.
    ///
    /// The address of a program is asked for with its lowest bit set. Its first page begins
    /// with the size of the file, which starts at the second page, and the part to begin with.
    /// After a part that ends well comes the next.
    pub(super) fn run(asked: u64, image: &Firmware, console: Option<Finding>) {
        agree(image);
        if asked & 1 == 1 && asked > PAGE {
            let console = console.map_or(0, |found| found.start);
            let first = state::with(|s| s.reach.load::<u64>((asked & !1).saturating_add(8)));
            for part in first.unwrap_or(0).. {
                match program(asked & !1, console, part) {
                    Ok(true) => {}
                    Ok(false) => break,
                    Err(status) => {
                        let _ = writeln!(Console, "the program cannot run: {:#x}", status.0);
                        break;
                    }
                }
            }
            agree(image);
        } else {
            cause(asked, image);
        }
    }

    /// Runs one part of the program. It is told the part and the address of the console's
    /// registers in its load options. Says whether there is another part.
    fn program(at: u64, console: u64, part: u64) -> Result<bool, Status> {
        let place = |value: *const u64| value.expose_provenance() as Address;
        let (file, length) = state::with(|s| {
            let length: u64 = s.reach.load(at)?;
            let pages = length.div_ceil(PAGE).saturating_add(1);
            if part == 0 {
                let there = Place {
                    mode: 2,
                    address: at,
                };
                s.memory.allocate_pages(there, Kind::LOADER_DATA, pages)?;
            }
            Ok::<_, Status>((at.saturating_add(PAGE), length))
        })?;
        let options = [console, part, file, length];
        let firmware = state::with(|s| s.images.firmware());
        let mut handle = 0;
        images::load_image(0, firmware, 0, file, length, place(&raw mut handle)).done()?;
        let handle = core::hint::black_box(handle);
        state::with(|s| {
            let id = crate::protocols::protocol(LOADED_IMAGE);
            let own = s.handles.find(handle, id).map_err(|_| Status::NOT_FOUND)?;
            let image: LoadedImage = s.reach.load(own)?;
            let image = LoadedImage {
                options_size: 32,
                options: place(options.as_ptr()),
                ..image
            };
            s.reach.store(own, image)
        })?;
        let (mut size, mut data) = (0, 0);
        let status = images::start_image(handle, place(&raw mut size), place(&raw mut data));
        let (size, data) = core::hint::black_box((size, data));
        let _ = writeln!(
            Console,
            "part {part} ended with {:#x}, {size} bytes",
            status.0
        );
        if data != 0 {
            state::with(|s| {
                let _ = write!(Console, "it says: ");
                for &byte in s.reach.bytes(data, size)?.iter().filter(|b| **b != 0) {
                    let _ = write!(Console, "{}", char::from(byte));
                }
                let _ = writeln!(Console);
                s.memory.free_pool(data)
            })?;
        }
        Ok(status == Status::SUCCESS)
    }

    /// Compares the page tables with what the processor finds.
    fn agree(image: &Firmware) {
        let pages = state::with(|s| pages::check::agrees(s.reach.tables(), image.whole()));
        let _ = match pages {
            Some(pages) => writeln!(Console, "the processor agrees on {pages} pages"),
            None => writeln!(Console, "the processor does not agree with the tables"),
        };
    }

    /// Causes the fault of this number. 0 causes none, and the address of a page is one to
    /// store to, which may or may not fault.
    fn cause(asked: u64, image: &Firmware) {
        let _ = writeln!(Console, "planted fault {asked}");
        // SAFETY: each of the numbered accesses faults, and no code runs after it. An
        // address is one the test has chosen, that nothing uses.
        unsafe {
            match asked {
                1 => store(image.code),
                2 => asm!("br {}", in(reg) address(&raw const PSCI), options(noreturn)),
                3 => asm!("2: stp xzr, xzr, [sp, #-16]!", "b 2b", options(noreturn)),
                4 => store(0),
                5 => asm!("brk #0", options(noreturn)),
                6 => overflow(asked),
                7 => store(image.constants),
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
