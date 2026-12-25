// SPDX-License-Identifier: MIT
//! The registers of devices: the debug console, the interrupt controller, and virtio devices.
//!
//! Each access is one aligned 32-bit load or store without write-back, which a monitor
//! that traps it can decode from its fault report.

#![allow(unsafe_code)]

use core::arch::asm;
use core::fmt;
use core::sync::atomic::{AtomicUsize, Ordering};

use lean_boot::plan;
use lean_boot_mapping::Tables;
use lean_boot_tree::Finding;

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
    /// Turns the device on.
    ///
    /// # Safety
    ///
    /// `found` comes from [`plan::console`].
    pub(crate) unsafe fn start(found: &Finding) {
        let Ok(address) = usize::try_from(found.start) else {
            return;
        };
        // SAFETY: by the caller's promise a PL011 is here, with this register, and no RAM is.
        // The device has no access to memory.
        unsafe { store(address.wrapping_add(CONTROL), ON) };
        CONSOLE.store(address, Ordering::Relaxed);
    }
}

impl Console {
    /// Sends bytes as they are.
    pub(crate) fn send(bytes: &[u8]) {
        let address = CONSOLE.load(Ordering::Relaxed);
        if address != 0 {
            for &byte in bytes {
                // SAFETY: only `start` sets the address, to that of a PL011.
                unsafe { store(address.wrapping_add(DATA), u32::from(byte)) };
            }
        }
    }
}

impl fmt::Write for Console {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        for line in text.split_inclusive('\n') {
            match line.strip_suffix('\n') {
                Some(line) => {
                    Self::send(line.as_bytes());
                    Self::send(b"\r\n");
                }
                None => Self::send(line.as_bytes()),
            }
        }
        Ok(())
    }
}

/// The registers of a virtio device, or of the clock.
pub(crate) struct Registers {
    start: usize,
    /// The bytes of those that the firmware uses.
    extent: u64,
}

impl Registers {
    /// Maps those that the device tree tells of, if the firmware can use them.
    pub(crate) fn map(tables: &mut Tables<'_>, found: &Finding, extent: u64) -> Option<Self> {
        let mapped = tables.device(found.start, found.length, extent, 4);
        mapped.ok()?;
        let start = usize::try_from(found.start).ok()?;
        Some(Self { start, extent })
    }

    /// The address of a register, if there is one at this offset.
    fn at(&self, register: u32) -> Option<usize> {
        let good = register.is_multiple_of(4) && u64::from(register) < self.extent;
        good.then(|| self.start.wrapping_add(register as usize))
    }

    /// Loads one, or 0 if there is none.
    pub(crate) fn read(&self, register: u32) -> u32 {
        // SAFETY: `map` has made sure that a device's registers are here.
        self.at(register).map_or(0, |at| unsafe { load(at) })
    }

    /// Stores to one, if there is one.
    pub(crate) fn write(&self, register: u32, value: u32) {
        if let Some(at) = self.at(register) {
            // SAFETY: as above. The driver tells the device only of memory that it gives it, and
            // the core has seen to that for every address.
            unsafe { store(at, value) };
        }
    }
}

/// Registers of a GICv2 (GIC architecture 2.0, chapter 4). `GICD_CTLR`: on or off.
const DISTRIBUTOR_CONTROL: usize = 0;
/// `GICD_ISENABLER0`: turns interrupts on, 32 in a word.
const ENABLE: usize = 0x100;
/// `GICD_ICENABLER0`: turns them off.
const DISABLE: usize = 0x180;
/// `GICD_IPRIORITYR0`: a byte for each interrupt, of which 0 is the most urgent.
const PRIORITY: usize = 0x400;
/// `GICD_ITARGETSR0`: a byte for each, with a bit for each processor that gets it.
const TARGETS: usize = 0x800;
/// `GICD_ICFGR0`: two bits for each, of which the higher says that it is edge-triggered.
const TRIGGERS: usize = 0xc00;
/// `GICC_CTLR`: on or off.
const INTERFACE_CONTROL: usize = 0;
/// `GICC_PMR`: interrupts at least this urgent are let through.
const LOWEST: usize = 4;
/// `GICC_IAR`: takes the most urgent interrupt.
const TAKE: usize = 0xc;
/// `GICC_EOIR`: finishes one.
const FINISH: usize = 0x10;
/// The priority of every interrupt of a word. They need no order.
const MIDDLE: u32 = 0x8080_8080;
/// The first interrupt of a device, and the end of them.
const DEVICES: core::ops::Range<u32> = 32..1020;
/// The most devices whose interrupts are on.
pub(crate) const MOST: usize = 16;
// `plan::interrupts` checks that the controller has every register used here.
const _: () = assert!(TRIGGERS as u64 + 256 == plan::DISTRIBUTOR_EXTENT);
const _: () = assert!(FINISH as u64 + 4 == plan::INTERFACE_EXTENT);

/// What was taken from the interrupt controller.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Taken {
    /// Nothing: there is no interrupt any more.
    Nothing,
    /// The timer's interrupt.
    Timer,
    /// That of a device.
    Device(u32),
}

/// The interrupt controller, of which the firmware uses the timer's interrupt and those of its
/// devices.
pub(crate) struct Interrupts {
    distributor: usize,
    interface: usize,
    timer: u32,
    /// What `GICC_IAR` gave for the interrupt that is being handled.
    taken: u32,
    /// The interrupts of devices that are on, or 0.
    on: [u32; MOST],
}

/// Where a word with so many interrupts in it is, from the first one of its kind, and the
/// lowest interrupt's place in it.
fn word(number: u32, each: u32) -> (usize, u32) {
    let index = number.checked_div(each).unwrap_or(0) << 2;
    (index as usize, number.checked_rem(each).unwrap_or(0))
}

impl Interrupts {
    /// The controller that the device tree describes.
    ///
    /// # Safety
    ///
    /// `found` comes from [`plan::interrupts`], and the tables it was given are in use.
    pub(crate) unsafe fn new(found: &plan::Interrupts) -> Self {
        let address = |at| usize::try_from(at).unwrap_or(0);
        Self {
            distributor: address(found.distributor),
            interface: address(found.interface),
            timer: found.timer,
            taken: 0,
            on: [0; MOST],
        }
    }

    fn set(&self, base: usize, register: usize, value: u32) {
        // SAFETY: by `new`, a controller is here, and it has no access to memory.
        unsafe { store(base.wrapping_add(register), value) };
    }

    fn get(&self, base: usize, register: usize) -> u32 {
        // SAFETY: as in `set`.
        unsafe { load(base.wrapping_add(register)) }
    }

    /// Lets the timer's interrupt through, and no other.
    pub(crate) fn start(&self) {
        self.set(self.distributor, DISTRIBUTOR_CONTROL, 0);
        self.set(self.distributor, DISABLE, u32::MAX);
        // The others of its word are off, so they can have the same priority.
        let (at, _) = word(self.timer, 4);
        self.set(self.distributor, PRIORITY.wrapping_add(at), MIDDLE);
        self.set(self.distributor, ENABLE, 1_u32.wrapping_shl(self.timer));
        self.set(self.distributor, DISTRIBUTOR_CONTROL, 1);
        self.set(self.interface, LOWEST, 0xff);
        self.set(self.interface, INTERFACE_CONTROL, 1);
    }

    /// Lets the interrupt of a device through, to this processor. `false` if the controller does
    /// not have it, or too many are on.
    pub(crate) fn enable(&mut self, number: u32, edge: bool) -> bool {
        if self.on.contains(&number) {
            return true;
        }
        if !DEVICES.contains(&number) {
            return false;
        }
        let Some(place) = self.on.iter_mut().find(|place| **place == 0) else {
            return false;
        };
        *place = number;
        let (at, _) = word(number, 4);
        self.set(self.distributor, PRIORITY.wrapping_add(at), MIDDLE);
        // The first word says which processor reads it. If there is only one, all of this is 0.
        let own = self.get(self.distributor, TARGETS) & 0xff;
        let all = own.wrapping_mul(0x0101_0101);
        self.set(self.distributor, TARGETS.wrapping_add(at), all);
        let (at, place) = word(number, 16);
        let register = TRIGGERS.wrapping_add(at);
        let bit = 2_u32.wrapping_shl(place << 1);
        let old = self.get(self.distributor, register);
        let new = if edge { old | bit } else { old & !bit };
        self.set(self.distributor, register, new);
        let (at, place) = word(number, 32);
        let (register, bit) = (ENABLE.wrapping_add(at), 1_u32.wrapping_shl(place));
        self.set(self.distributor, register, bit);
        self.get(self.distributor, register) & bit != 0
    }

    /// Keeps an interrupt of a device from coming.
    pub(crate) fn disable(&mut self, number: u32) {
        let places = self.on.iter_mut().filter(|place| **place == number);
        places.for_each(|place| *place = 0);
        let (at, place) = word(number, 32);
        let bit = 1_u32.wrapping_shl(place);
        self.set(self.distributor, DISABLE.wrapping_add(at), bit);
    }

    /// Turns the controller off, as an operating system expects to find it.
    pub(crate) fn stop(&mut self) {
        self.set(self.interface, INTERFACE_CONTROL, 0);
        self.set(self.distributor, DISABLE, u32::MAX);
        for number in core::mem::take(&mut self.on) {
            if number != 0 {
                self.disable(number);
            }
        }
        self.set(self.distributor, DISTRIBUTOR_CONTROL, 0);
    }

    /// Takes an interrupt. [`Self::finish`] has to follow, unless there was none.
    pub(crate) fn take(&mut self) -> Taken {
        self.taken = self.get(self.interface, TAKE);
        match self.taken & 0x3ff {
            number if number == self.timer => Taken::Timer,
            1020.. => Taken::Nothing,
            number => Taken::Device(number),
        }
    }

    /// Finishes the one that was taken.
    pub(crate) fn finish(&self) {
        self.set(self.interface, FINISH, self.taken);
    }
}
