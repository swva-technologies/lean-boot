// SPDX-License-Identifier: MIT
//! The registers of devices: the debug console and the interrupt controller.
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

/// Loads a register.
///
/// # Safety
///
/// The address is that of a device's register.
unsafe fn load(address: usize) -> u32 {
    let value: u32;
    // SAFETY: the caller's promise.
    unsafe {
        asm!(
            "ldr {value:w}, [{address}]",
            value = out(reg) value,
            address = in(reg) address,
            options(nostack, preserves_flags),
        );
    }
    value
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

/// Registers of a GICv2 (GIC architecture 2.0, chapter 4). `GICD_CTLR`: on or off.
const DISTRIBUTOR_CONTROL: usize = 0;
/// `GICD_ISENABLER0`: turns on the interrupts below 32, one bit each.
const ENABLE: usize = 0x100;
/// `GICD_ICENABLER0`: turns them off.
const DISABLE: usize = 0x180;
/// `GICD_IPRIORITYR0`: a byte for each interrupt, of which 0 is the most urgent.
const PRIORITY: usize = 0x400;
/// `GICC_CTLR`: on or off.
const INTERFACE_CONTROL: usize = 0;
/// `GICC_PMR`: interrupts at least this urgent are let through.
const LOWEST: usize = 4;
/// `GICC_IAR`: takes the most urgent interrupt.
const TAKE: usize = 0xc;
/// `GICC_EOIR`: finishes one.
const FINISH: usize = 0x10;
// `plan::interrupts` checks that the controller has every register used here.
const _: () = assert!(PRIORITY as u64 + 32 == plan::DISTRIBUTOR_EXTENT);
const _: () = assert!(FINISH as u64 + 4 == plan::INTERFACE_EXTENT);

/// The interrupt controller, of which the firmware uses the timer's interrupt alone.
pub(crate) struct Interrupts {
    distributor: usize,
    interface: usize,
    timer: u32,
    /// What `GICC_IAR` gave for the interrupt that is being handled.
    taken: u32,
}

impl Interrupts {
    /// The controller that the device tree describes.
    ///
    /// # Safety
    ///
    /// `found` comes from [`plan::interrupts`], and its registers are mapped as those of a device.
    pub(crate) unsafe fn new(found: &plan::Interrupts) -> Self {
        let address = |at| usize::try_from(at).unwrap_or(0);
        Self {
            distributor: address(found.distributor.start),
            interface: address(found.interface.start),
            timer: found.timer,
            taken: 0,
        }
    }

    fn set(&self, base: usize, register: usize, value: u32) {
        // SAFETY: by `new`, a controller is here, and it has no access to memory.
        unsafe { store(base.wrapping_add(register), value) };
    }

    /// Lets the timer's interrupt through, and no other.
    pub(crate) fn start(&self) {
        self.set(self.distributor, DISTRIBUTOR_CONTROL, 0);
        self.set(self.distributor, DISABLE, u32::MAX);
        // Every interrupt of its word gets the same priority, since the others are off.
        let word = usize::try_from(self.timer & !3).unwrap_or(0);
        self.set(self.distributor, PRIORITY.wrapping_add(word), 0x8080_8080);
        self.set(self.distributor, ENABLE, 1_u32.wrapping_shl(self.timer));
        self.set(self.distributor, DISTRIBUTOR_CONTROL, 1);
        self.set(self.interface, LOWEST, 0xff);
        self.set(self.interface, INTERFACE_CONTROL, 1);
    }

    /// Turns the controller off, as an operating system expects to find it.
    pub(crate) fn stop(&self) {
        self.set(self.interface, INTERFACE_CONTROL, 0);
        self.set(self.distributor, DISABLE, u32::MAX);
        self.set(self.distributor, DISTRIBUTOR_CONTROL, 0);
    }

    /// Takes an interrupt, and says whether it is the timer's. Another number means that there
    /// is none any more.
    pub(crate) fn take(&mut self) -> bool {
        // SAFETY: as in `set`.
        self.taken = unsafe { load(self.interface.wrapping_add(TAKE)) };
        self.taken & 0x3ff == self.timer
    }

    /// Finishes the one that was taken.
    pub(crate) fn finish(&self) {
        self.set(self.interface, FINISH, self.taken);
    }
}
