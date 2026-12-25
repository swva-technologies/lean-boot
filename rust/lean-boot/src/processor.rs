// SPDX-License-Identifier: MIT
//! The processor: its interrupt mask, its clock, its caches, and sleep.

#![allow(unsafe_code)]

use core::arch::asm;

/// The bit of `DAIF` that masks interrupts.
const MASKED: u64 = 1 << 7;

/// Runs something with interrupts masked, and puts the mask back as it was.
pub(crate) fn masked<T>(work: impl FnOnce() -> T) -> T {
    let old = mask();
    let done = work();
    put_back(old);
    done
}

/// Runs something with interrupts let through, and puts the mask back as it was.
pub(crate) fn unmasked<T>(work: impl FnOnce() -> T) -> T {
    let old = mask();
    unmask();
    let done = work();
    put_back(old);
    done
}

/// Masks interrupts, and gives the mask as it was.
pub(crate) fn mask() -> u64 {
    let old: u64;
    // SAFETY: changes only when interrupts are taken. Without `nomem`, no load or store moves
    // out of the part that is masked.
    unsafe { asm!("mrs {}, daif", "msr daifset, #2", out(reg) old, options(nostack)) };
    old
}

/// Lets interrupts through.
pub(crate) fn unmask() {
    // SAFETY: the handler in `start.rs` keeps every register, and waits for its state with
    // `State`'s own lock, which masks interrupts.
    unsafe { asm!("msr daifclr, #2", "isb", options(nostack)) };
}

fn put_back(old: u64) {
    if old & MASKED == 0 {
        unmask();
    } else {
        mask();
    }
}

/// Sleeps until an interrupt is pending, whether or not it is masked.
pub(crate) fn sleep() {
    // SAFETY: only waits.
    unsafe { asm!("dsb sy", "wfi", options(nostack, preserves_flags)) };
}

/// Ticks of the clock per second.
pub(crate) fn frequency() -> u64 {
    let frequency: u64;
    // SAFETY: reads a register.
    unsafe {
        asm!("mrs {}, cntfrq_el0", out(reg) frequency, options(nomem, nostack, preserves_flags));
    }
    frequency
}

/// Ticks of the clock so far.
pub(crate) fn now() -> u64 {
    let now: u64;
    // SAFETY: reads a register, after everything that came before.
    unsafe { asm!("isb", "mrs {}, cntvct_el0", out(reg) now, options(nostack, preserves_flags)) };
    now
}

/// How many instructions were executed since whoever started the firmware started performance
/// counter 0. It has 32 bits, so this has to be called at least once each time that it runs over.
#[cfg(feature = "counted")]
pub(crate) fn executed() -> u64 {
    use core::sync::atomic::{AtomicU64, Ordering};

    static OVER: AtomicU64 = AtomicU64::new(0);
    let (count, over): (u64, u64);
    // SAFETY: reads registers, after everything that came before, and clears the sign that the
    // counter ran over. If it does so between the two, the next call sees it.
    unsafe {
        asm!(
            "isb",
            "mrs {over}, pmovsclr_el0",
            "msr pmovsclr_el0, {over}",
            "isb",
            "mrs {count}, pmevcntr0_el0",
            over = out(reg) over,
            count = out(reg) count,
            options(nostack, preserves_flags),
        );
    }
    let more = (over & 1) << 32;
    OVER.fetch_add(more, Ordering::Relaxed)
        .saturating_add(more)
        .saturating_add(count)
}

/// Prints how many instructions were executed.
#[cfg(feature = "counted")]
pub(crate) fn say_executed(until: &str) {
    use core::fmt::Write;

    let count = executed();
    let _ = writeln!(
        crate::registers::Console,
        "{count} instructions until {until}"
    );
}

/// Makes the clock interrupt from this time on, or not at all.
pub(crate) fn wake_at(time: Option<u64>) {
    let (time, control) = time.map_or((0, 0), |time| (time, 1_u64));
    // SAFETY: the timer is the firmware's while boot services run, and touches no memory.
    unsafe {
        asm!(
            "msr cntv_cval_el0, {}",
            "msr cntv_ctl_el0, {}",
            "isb",
            in(reg) time,
            in(reg) control,
            options(nostack, preserves_flags),
        );
    }
}

/// Lets programs use floating point and SIMD, as UEFI has it.
pub(crate) fn allow_floating_point() {
    // SAFETY: the firmware itself uses neither.
    unsafe { asm!("msr cpacr_el1, {}", "isb", in(reg) 3_u64 << 20, options(nomem, nostack)) };
}

/// Makes instruction fetches see what was stored at these addresses.
///
/// The range is of whole pages that are mapped.
pub(crate) fn publish_code(start: u64, end: u64) {
    // SAFETY: maintenance by address changes nothing that a load can see, and the addresses
    // are mapped, so it does not fault.
    unsafe {
        asm!(
            "mrs {line}, ctr_el0",
            "ubfx {line}, {line}, #16, #4",
            "mov {step}, #4",
            "lsl {step}, {step}, {line}",
            "2:",
            "cmp {at}, {end}",
            "b.hs 3f",
            "dc cvau, {at}",
            "add {at}, {at}, {step}",
            "b 2b",
            "3:",
            "dsb ish",
            "ic ialluis",
            "dsb ish",
            "isb",
            line = out(reg) _,
            step = out(reg) _,
            at = inout(reg) start => _,
            end = in(reg) end,
            options(nostack),
        );
    }
}
