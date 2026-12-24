// SPDX-License-Identifier: MIT
//! The registers of devices.
//!
//! Each access is one aligned 32-bit load or store without write-back, which a monitor
//! that traps it can decode from its fault report.

#![allow(unsafe_code)]

use core::arch::asm;
use core::fmt;
use core::sync::atomic::{AtomicUsize, Ordering};

use lean_boot::plan::{self, Image};
use lean_boot_tree::Findings;

/// The address of the debug console's PL011, or 0. It is changed once, at startup, by a
/// plain store: exclusive accesses do not work before the MMU is on.
static CONSOLE: AtomicUsize = AtomicUsize::new(0);

/// `UARTDR`: a byte to send.
const DATA: usize = 0x00;
/// `UARTCR`: which parts are on.
const CONTROL: usize = 0x30;
// `plan::console` checks that a console has every register used here.
const _: () = assert!(CONTROL as u64 + 4 == plan::CONSOLE_EXTENT && DATA < CONTROL);
/// The device, its sender and its receiver.
const ON: u32 = 0x301;

/// Stores to a register.
///
/// # Safety
///
/// The address is that of a device's register, and storing `value` there makes the device
/// touch no memory.
unsafe fn store(address: usize, value: u32) {
    // SAFETY: the caller's promise.
    unsafe {
        asm!(
            "str {value:w}, [{address}]",
            value = in(reg) value,
            address = in(reg) address,
            options(nostack, preserves_flags),
        );
    }
}

/// The debug console: a PL011, if the device tree has one, and otherwise nothing. The
/// firmware uses it on QEMU, whose PL011 accepts every byte at once, so nothing waits.
#[derive(Clone, Copy)]
pub(crate) struct Console;

impl Console {
    /// Turns the device on, if there is one apart from all memory.
    pub(crate) fn start(findings: &Findings<'_>, image: &Image) {
        let registers = plan::console(findings, image);
        let Some(address) = registers.and_then(|r| usize::try_from(r.start).ok()) else {
            return;
        };
        // SAFETY: the device tree says that a PL011 is here, and `plan::console` that the
        // address is not in RAM. The device has no access to memory.
        unsafe { store(address.wrapping_add(CONTROL), ON) };
        CONSOLE.store(address, Ordering::Relaxed);
    }
}

impl fmt::Write for Console {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let address = CONSOLE.load(Ordering::Relaxed);
        if address == 0 {
            return Ok(());
        }
        for byte in text.bytes() {
            if byte == b'\n' {
                // SAFETY: only `start` sets the address, to that of a PL011.
                unsafe { store(address.wrapping_add(DATA), u32::from(b'\r')) };
            }
            // SAFETY: as above.
            unsafe { store(address.wrapping_add(DATA), u32::from(byte)) };
        }
        Ok(())
    }
}
