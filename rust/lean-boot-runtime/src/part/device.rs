// SPDX-License-Identifier: MIT
//! The disk that keeps variables, as the runtime part reaches it: the registers of its device, and the
//! memory that the device shares.
//!
//! The device may write to that memory at any time. So no reference to it is ever made. Each access is
//! volatile, and each part of a value is loaded once.

use core::arch::asm;
use core::ptr;

use lean_boot_runtime::Kept;
use lean_boot_runtime::lasting::{Broken, Medium, Room, Saved, Timed, fits};
use lean_boot_uefi::Address;
use lean_boot_variables::{Store, WORDS};
use lean_boot_virtio::disk::{Disk, SMALL};
use lean_boot_virtio::{Bus, EXTENT};

/// How long a save may take, in seconds.
const PATIENCE: u64 = 5;
/// The parts of a second between two looks at a device that is not done with its reset.
const LOOKS: u64 = 1000;

/// The clock that every guest has.
fn now() -> u64 {
    let ticks;
    // SAFETY: only reads the clock, and not before what comes earlier.
    unsafe { asm!("isb", "mrs {}, cntvct_el0", out(reg) ticks, options(nostack, preserves_flags)) };
    ticks
}

/// Its ticks in a second.
fn second() -> u64 {
    let ticks;
    // SAFETY: only reads a register.
    unsafe { asm!("mrs {}, cntfrq_el0", out(reg) ticks, options(nomem, nostack, preserves_flags)) };
    ticks
}

/// Lets a moment pass. An operating system owns the interrupts now, so nothing could end a sleep.
fn wait() {
    // SAFETY: changes nothing.
    unsafe { asm!("yield", options(nomem, nostack, preserves_flags)) };
}

/// The device.
struct Device {
    registers: Address,
    area: Address,
    /// The area as the device knows it.
    base: u64,
    /// When all has to be over.
    end: u64,
}

impl Device {
    /// The address of a register, if there is one at this offset.
    fn register(&self, register: u32) -> Option<u64> {
        let good = register.is_multiple_of(4) && u64::from(register) < EXTENT;
        good.then(|| self.registers.wrapping_add(register.into()))
    }

    /// The pointer to a value in the area, if all of it is inside. The area begins with a page.
    fn at<T>(&self, at: u32) -> Option<*mut T> {
        let inside = u64::from(at).saturating_add(size_of::<T>() as u64) <= SMALL.into();
        let address = self.area.wrapping_add(at.into()) as usize;
        let good = inside && address & align_of::<T>().wrapping_sub(1) == 0;
        good.then(|| ptr::with_exposed_provenance_mut(address))
    }

    /// Loads a number, or 0 from outside the area.
    fn load<T: Default>(&self, at: u32) -> T {
        self.at::<T>(at).map_or_else(T::default, |place| {
            // SAFETY: the firmware gave this memory to this device alone, and `at` has seen that the place
            // is in it and aligned. `T` is one of the numbers used below.
            unsafe { place.read_volatile() }
        })
    }

    /// Stores a number, or does nothing outside the area.
    fn store<T>(&self, at: u32, value: T) {
        if let Some(place) = self.at::<T>(at) {
            // SAFETY: as in `load`.
            unsafe { place.write_volatile(value) };
        }
    }
}

impl Bus for Device {
    fn read(&mut self, register: u32) -> u32 {
        let value: u32;
        let Some(address) = self.register(register) else {
            return 0;
        };
        // SAFETY: the firmware found a virtio device with this register here, and the operating system has
        // told where it is now. A monitor can decode this load from its fault report.
        unsafe {
            asm!("ldr {value:w}, [{address}]", value = out(reg) value, address = in(reg) address,
                options(nostack, preserves_flags));
        }
        value
    }

    fn write(&mut self, register: u32, value: u32) {
        if let Some(address) = self.register(register) {
            // SAFETY: as above. The driver tells the device only of memory of its own pool, and the core
            // has seen to that for every address.
            unsafe {
                asm!("str {value:w}, [{address}]", value = in(reg) value, address = in(reg) address,
                    options(nostack, preserves_flags));
            }
        }
    }

    fn base(&self) -> u64 {
        self.base
    }

    fn size(&self) -> u32 {
        SMALL
    }

    fn load8(&mut self, at: u32) -> u8 {
        self.load(at)
    }

    fn load16(&mut self, at: u32) -> u16 {
        self.load(at)
    }

    fn load32(&mut self, at: u32) -> u32 {
        self.load(at)
    }

    fn load64(&mut self, at: u32) -> u64 {
        self.load(at)
    }

    fn store8(&mut self, at: u32, value: u8) {
        self.store(at, value);
    }

    fn store16(&mut self, at: u32, value: u16) {
        self.store(at, value);
    }

    fn store64(&mut self, at: u32, value: u64) {
        self.store(at, value);
    }

    fn barrier(&mut self) {
        // SAFETY: only orders accesses, those to registers among them.
        unsafe { asm!("dmb sy", options(nostack, preserves_flags)) };
    }

    fn pause(&mut self, _: u32) -> bool {
        let start = now();
        let next = start.saturating_add(second().checked_div(LOOKS).unwrap_or(0));
        while now() < next.min(self.end) {
            wait();
        }
        start < self.end
    }
}

/// The memory for the work with the disk.
pub(crate) fn room(kept: &Kept) -> Option<&'static mut Room> {
    let room = ptr::with_exposed_provenance_mut::<Room>(kept.room as usize);
    // SAFETY: the firmware has allocated this for the part alone, and it is all numbers. By UEFI's rules
    // only one service runs at a time, and it asks for this once.
    unsafe { room.as_mut() }
}

/// Writes the variables to the disk.
///
/// The device is started for it and reset afterwards. So whatever an operating system does in between,
/// such as writing its memory to a disk, turning the machine off and going on later from there, the part
/// has no state of a device that could be wrong. If somebody else has written to the disk since the part
/// last did, it holds something newer, and nothing is written.
///
/// # Errors
///
/// The disk has failed, or is not as it was.
pub(crate) fn save(
    kept: &mut Kept,
    store: &mut Store<WORDS>,
    copy: &mut [u64; WORDS],
) -> Result<(), Broken> {
    let end = now().saturating_add(second().saturating_mul(PATIENCE));
    let device = Device {
        registers: kept.registers,
        area: kept.area,
        base: kept.base,
        end,
    };
    let mut disk = Disk::start(device, false).map_err(|_| Broken)?;
    let done = fits(&disk).map_err(|_| Broken).and_then(|()| {
        let more = || {
            wait();
            now() < end
        };
        write(&mut Timed(&mut disk, more), &mut kept.saved, store, copy)
    });
    disk.stop();
    done
}

/// Writes them if the disk is as it was.
fn write(
    disk: &mut impl Medium,
    saved: &mut Saved,
    store: &mut Store<WORDS>,
    copy: &mut [u64; WORDS],
) -> Result<(), Broken> {
    if !saved.is_as_before(disk, copy)? {
        return Err(Broken);
    }
    saved.save(disk, store, copy)
}
