// SPDX-License-Identifier: MIT
//! The bare-metal form: entry, console, exit and instruction counting.
//!
//! It runs at EL1 with the MMU off, on a machine with semihosting. Its counts are exact
//! when QEMU runs with `-icount`.

#![allow(unsafe_code)]

use core::arch::{asm, global_asm};
use core::fmt::{self, Write};
use core::hint::black_box;
use core::panic::PanicInfo;

use lean_boot_memory::{ENTRIES, Kind, Place, words};

use crate::memory::{Calls, Linked, Maps, Prepare, Space};
use crate::replay::{self, BLANK};
use crate::written_memory::Written;
use crate::{MAPS, READERS, ROOM, written};

global_asm!(
    ".section .text.entry, \"ax\"",
    ".global entry",
    "entry:",
    "adrp x9, stack_top",
    "add x9, x9, :lo12:stack_top",
    "mov sp, x9",
    "bl {run}",
    run = sym run,
);

/// Replays, measures and stops the machine with the result.
extern "C" fn run() -> ! {
    let mut good = true;
    for (name, read) in READERS {
        good &= match replay::replay(read) {
            Ok(calls) => writeln!(
                Console,
                "device tree, {name}: {calls} answers agree with the specification"
            ),
            Err(e) => writeln!(Console, "device tree, {name}: {e}").and(Err(fmt::Error)),
        }
        .is_ok();
    }
    let mut space = Space::new();
    for (name, live) in MAPS {
        good &= match live(&mut space) {
            Ok(calls) => writeln!(
                Console,
                "memory map, {name}: {calls} answers agree with the specification"
            ),
            Err(e) => writeln!(Console, "memory map, {name}: {e}").and(Err(fmt::Error)),
        }
        .is_ok();
    }
    let measured = measure().and_then(|()| measure_map(&mut space));
    stop(u64::from(!(good && measured.is_some())))
}

/// Counts the instructions of calls on a small map and on one that is nearly full.
fn measure_map(space: &mut Space) -> Option<()> {
    for more in [2, 1000] {
        let (entries, linked) = calls::<Linked>(space, more)?;
        let (same, direct) = calls::<Written>(space, more)?;
        if entries != same {
            return None;
        }
        writeln!(Console, "memory map of {entries} entries, instructions:").ok()?;
        let names = [
            "to allocate a page",
            "to free it",
            "to allocate a block",
            "to free it",
            "to refuse an old key",
            "to read the map",
        ];
        for ((name, lean), rust) in names.iter().zip(linked).zip(direct) {
            // A count of 0 means that nothing was counted.
            if lean == 0 || rust == 0 {
                return None;
            }
            writeln!(
                Console,
                "  {name}: {lean} instructions compiled from Lean, {rust} written in Rust"
            )
            .ok()?;
        }
    }
    Some(())
}

/// The entries of a map in which so many pages were given out one at a time, of two kinds in
/// turn, and the instructions of one call of each sort. The free memory is below all of them,
/// so a call has to look at every entry, and to move each if their number changes.
fn calls<M: Maps>(space: &mut Space, pages: u32) -> Option<(u64, [u64; 6])> {
    const RAM: u64 = 0x4000_0000;
    let start = M::start::<{ words(ENTRIES) }, ENTRIES>(space)?;
    let start = start.add(RAM, 1 << 30).ok()?;
    let start = start.take(RAM, 1 << 20, Kind::BOOT_CODE).ok()?;
    let mut map = start.done();
    let kinds = [Kind::LOADER_CODE, Kind::LOADER_DATA].into_iter().cycle();
    for (kind, _) in kinds.zip(0..pages) {
        map.allocate_pages(kind, Place::ANY, 1).ok()?;
    }
    let old = map.key().checked_sub(1)?;
    let entries = map.count();
    let mut counts = [0; 6];
    let [page, free_page, block, free_block, refuse, read] = &mut counts;
    let kind = black_box(Kind::BOOT_DATA);
    let at = count(page, || map.allocate_pages(kind, Place::ANY, 1)).ok()?;
    count(free_page, || map.free_pages(black_box(at), 1)).ok()?;
    let at = count(block, || map.allocate_pool(kind, black_box(100))).ok()?;
    count(free_block, || map.free_pool(black_box(at))).ok()?;
    let refused = count(refuse, || map.exit(black_box(old)));
    let sum = count(read, || {
        (0..map.count()).try_fold(0_u64, |sum, i| Some(sum ^ map.entry(i)?.pages))
    });
    black_box(sum?);
    (refused.is_err() && map.count() == entries).then_some((entries, counts))
}

/// Does something and counts its instructions.
fn count<T>(instructions: &mut u64, work: impl FnOnce() -> T) -> T {
    let start = retired();
    let done = black_box(work());
    *instructions = retired().wrapping_sub(start);
    done
}

/// Counts the instructions of reading one tree, like that of QEMU's `virt` board.
fn measure() -> Option<()> {
    let mut memory = [0; 4096];
    let size = replay::first(&mut memory).ok()?;
    let tree = black_box(memory.get(..size)?);
    let mut words = [0; lean_boot_tree::words(ROOM)];
    let mut found = [BLANK; ROOM];

    let start = retired();
    let linked = lean_boot_tree::read(tree, &mut words).map(|f| f.count());
    let middle = retired();
    let direct = written::read(tree, &mut found);
    let end = retired();
    let (lean, rust) = (middle.wrapping_sub(start), end.wrapping_sub(middle));
    let nothing = retired().wrapping_sub(end);
    let first = black_box(*tree.first_chunk()?);
    let start = retired();
    let stated = black_box(lean_boot_tree::size(first));
    let sized = retired().wrapping_sub(start).saturating_sub(nothing);

    // A count of 0 means that nothing was counted.
    if linked != direct || linked.ok()? == 0 || stated != Some(size) || lean == 0 || rust == 0 {
        return None;
    }
    let count = linked.ok()?;
    writeln!(
        Console,
        "device tree: {size} bytes and {count} findings take {lean} instructions compiled \
         from Lean, {rust} written in Rust; the size alone takes {sized}"
    )
    .ok()
}

/// Instructions retired so far, from performance counter 0.
fn retired() -> u64 {
    /// The architectural event "instruction architecturally executed".
    const INST_RETIRED: u64 = 8;
    let count;
    // SAFETY: the program owns the performance monitor, and these registers affect no
    // memory. Setting them again to the same values keeps the count. Without `nomem`, no
    // load or store moves across.
    unsafe {
        asm!(
            "msr pmevtyper0_el0, {event}",
            "msr pmcntenset_el0, {one}",
            "msr pmcr_el0, {one}",
            "isb",
            "mrs {count}, pmevcntr0_el0",
            event = in(reg) INST_RETIRED,
            one = in(reg) 1_u64,
            count = lateout(reg) count,
            options(nostack, preserves_flags),
        );
    }
    count
}

/// The host's terminal, through semihosting.
struct Console;

impl Write for Console {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        /// `SYS_WRITEC`: print the byte at the given address.
        const WRITE_BYTE: u64 = 3;
        for byte in text.as_bytes() {
            semihost(WRITE_BYTE, core::ptr::from_ref(byte).cast());
        }
        Ok(())
    }
}

/// Ends the run with an exit code.
fn stop(code: u64) -> ! {
    /// `SYS_EXIT`, whose argument is a reason and a code.
    const EXIT: u64 = 0x18;
    /// `ADP_Stopped_ApplicationExit`.
    const FINISHED: u64 = 0x2_0026;
    let argument = [FINISHED, code];
    loop {
        semihost(EXIT, argument.as_ptr());
    }
}

/// Makes a semihosting call that only reads its argument.
fn semihost(operation: u64, argument: *const u64) {
    // SAFETY: both callers pass a pointer to live data of the size their operation reads.
    unsafe {
        asm!(
            "hlt #0xf000",
            inout("x0") operation => _,
            in("x1") argument,
            options(nostack, readonly),
        );
    }
}

#[panic_handler]
fn panic(info: &PanicInfo<'_>) -> ! {
    let _ = writeln!(Console, "{info}");
    stop(1)
}
