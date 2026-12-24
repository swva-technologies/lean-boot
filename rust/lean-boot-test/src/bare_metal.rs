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

use crate::replay::{self, BLANK};
use crate::{READERS, ROOM, written};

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
    stop(u64::from(!(good && measure().is_some())))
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
