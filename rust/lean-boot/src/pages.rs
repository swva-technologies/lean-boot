// SPDX-License-Identifier: MIT
//! Turns the page tables on.

#![allow(unsafe_code)]

use core::arch::asm;

use lean_boot::plan::Image;
use lean_boot::tables::{MEMORY_TYPES, Tables};

/// `TCR_EL1`: 39-bit addresses in 4 KiB granules from `TTBR0_EL1`, whose tables are read
/// through the caches and shared, and nothing from `TTBR1_EL1`.
const TRANSLATION: u64 = 25 | 1 << 8 | 1 << 10 | 3 << 12 | 1 << 23;
/// The field of it that limits physical addresses.
const SIZE_SHIFT: u32 = 32;
/// The largest value of that field with 4 KiB granules and no 52-bit addresses: 48 bits.
const LARGEST_SIZE: u64 = 5;
/// `SCTLR_EL1` with the MMU, the caches and the stack's alignment check on. The other bits
/// are those the architecture's first version keeps at 1.
const CONTROL: u64 = 0x30d0_0800 | 1 | 1 << 2 | 1 << 3 | 1 << 12;

/// Turns on the MMU and the caches.
///
/// # Safety
///
/// The MMU is off. The tables map the running code, the stack and everything that is
/// borrowed to themselves, with the access each needs, and they stay as they are.
pub(crate) unsafe fn turn_on(tables: &Tables<'_>, image: &Image) {
    let size: u64;
    // SAFETY: reads a register that says what the processor can do.
    unsafe {
        asm!("mrs {}, id_aa64mmfr0_el1", out(reg) size, options(nomem, nostack, preserves_flags));
    }
    let size = (size & 0xf).min(LARGEST_SIZE);
    // SAFETY: the caller promises that memory looks the same after this. What the firmware
    // wrote so far went past the caches, so any line they hold of its image is older and is
    // dropped first. The device tree was only read.
    unsafe {
        asm!(
            "dsb sy",
            "mrs {line}, ctr_el0",
            "ubfx {line}, {line}, #16, #4",
            "mov {step}, #4",
            "lsl {step}, {step}, {line}",
            "2:",
            "dc ivac, {at}",
            "add {at}, {at}, {step}",
            "cmp {at}, {end}",
            "b.lo 2b",
            "dsb sy",
            "msr mair_el1, {types}",
            "msr tcr_el1, {translation}",
            "msr ttbr0_el1, {root}",
            "isb",
            "tlbi vmalle1",
            "ic iallu",
            "dsb nsh",
            "isb",
            "msr sctlr_el1, {control}",
            "isb",
            line = out(reg) _,
            step = out(reg) _,
            at = inout(reg) image.whole.start => _,
            end = in(reg) image.whole.end,
            types = in(reg) MEMORY_TYPES,
            translation = in(reg) TRANSLATION | size << SIZE_SHIFT,
            root = in(reg) tables.root(),
            control = in(reg) CONTROL,
            options(nostack),
        );
    }
}

/// What the processor finds for an address in the tables that are on.
#[cfg(feature = "planted-faults")]
pub(crate) mod check {
    use super::asm;
    use lean_boot::tables::{Access, LIMIT, PAGE, Tables};

    /// Where the processor would read, or write, for an address, if it may.
    fn ask(address: u64, write: bool) -> Option<u64> {
        let answer: u64;
        // SAFETY: the instruction looks an address up and touches no memory.
        unsafe {
            if write {
                asm!("at s1e1w, {}", "isb", "mrs {}, par_el1", in(reg) address, lateout(reg) answer,
                    options(nostack, preserves_flags));
            } else {
                asm!("at s1e1r, {}", "isb", "mrs {}, par_el1", in(reg) address, lateout(reg) answer,
                    options(nostack, preserves_flags));
            }
        }
        const FIELD: u64 = (1 << 48) - PAGE;
        (answer & 1 == 0).then_some(answer & FIELD)
    }

    /// Compares every page of the dense range, and one in 511 of all others, with what the
    /// tables say. Returns how many pages agree.
    pub(crate) fn agrees(tables: &Tables<'_>, dense: core::ops::Range<u64>) -> Option<u64> {
        let mut agreed: u64 = 0;
        let mut page = 0;
        while page < LIMIT {
            let access = tables.access(page);
            let read = access.is_some().then_some(page);
            let write = matches!(access, Some(Access::Data | Access::Device)).then_some(page);
            if ask(page, false) != read || ask(page, true) != write {
                return None;
            }
            agreed = agreed.saturating_add(1);
            // Outside the dense part, a step that is no power of two meets every offset.
            let step = if dense.contains(&page) { 1 } else { 511 };
            let next = page.saturating_add(PAGE.saturating_mul(step));
            page = if page < dense.start {
                next.min(dense.start)
            } else {
                next
            };
        }
        Some(agreed)
    }
}
