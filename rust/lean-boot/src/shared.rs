// SPDX-License-Identifier: MIT
//! The memory that a device shares with the firmware: where it is, and how it is reached.
//!
//! The device may write to it at any time. So no reference to it is ever made. Each access is
//! volatile, and each part of a value is loaded once.

#![allow(unsafe_code)]

use core::arch::asm;
use core::ops::Range;
use core::ptr;

use lean_boot::virtio::Bus;
use lean_boot_mapping::{Need, PAGE};
use lean_boot_memory::{Kind, Place};
use lean_boot_tree::{Finding, Findings, Kind as Found};

use crate::processor;
use crate::registers::Registers;
use crate::state::State;

/// The parts of a second between two looks at a device that is not done with its reset.
const LOOKS: u64 = 1000;

/// What the firmware may not put areas on.
pub(crate) struct Around<'f> {
    /// What the device tree describes.
    pub(crate) findings: &'f Findings<'f>,
    /// The device tree.
    pub(crate) tree: &'f Range<u64>,
    /// The firmware.
    pub(crate) image: &'f Range<u64>,
}

/// The first address of a range, and its length.
const fn span(range: &Finding) -> (u64, u64) {
    (range.start, range.length)
}

/// Whether this is an entry of the tree's reservation block, which comes from no node, that sets
/// all of a pool or a window aside. The devices it is for may use it then, and nobody else.
fn set_aside(kept: &Finding, range: &Finding) -> bool {
    kept.kind == Found::Reserved
        && kept.name == (0..0)
        && lean_boot_device::holds(span(kept), span(range))
}

/// Finds a place in a pool or a window that is out of the memory services' reach.
fn carve(around: &Around<'_>, range: &Finding, size: u64, given: &[(u64, u64)]) -> Option<u64> {
    let length = |range: &Range<u64>| (range.start, range.end.saturating_sub(range.start));
    let kept = around.findings.iter().filter(|f| match f.kind {
        Found::Pool => f.link != range.link,
        Found::Reserved => !set_aside(f, range),
        kind => kind == Found::Unmapped,
    });
    let taken = [length(around.tree), length(around.image)].into_iter();
    let taken = taken
        .chain(given.iter().copied())
        .chain(kept.map(|f| span(&f)))
        .filter(|&(_, length)| length != 0);
    lean_boot_device::place(span(range), size, taken)
}

/// Allocates pages in a window that the tree does not set aside, so that its memory is given out
/// as any other. The memory services give the highest place there is, so if that is not inside,
/// none is.
fn allocate(s: &mut State, window: &Finding, size: u64) -> Option<u64> {
    let last = window.start.saturating_add(window.length.saturating_sub(1));
    let pages = size.div_ceil(PAGE);
    let at = s
        .memory
        .allocate_pages(Place::below(last), Kind::BOOT_DATA, pages)
        .ok()?;
    if lean_boot_device::holds(span(window), (at, size)) {
        return Some(at);
    }
    let _ = s.memory.free_pages(at, pages);
    None
}

/// Finds memory of whole pages for a device, and counts it as in use. A device that names a
/// pool or a window gets a part of that or nothing.
fn area(
    s: &mut State,
    around: &Around<'_>,
    device: &Finding,
    size: u32,
    given: &[(u64, u64)],
) -> Result<u64, &'static str> {
    let size = u64::from(size);
    let at = if device.link == 0 {
        let pages = size.div_ceil(PAGE);
        s.memory
            .allocate_pages(Place::ANY, Kind::BOOT_DATA, pages)
            .map_err(|_| "there is no memory for it")?
    } else {
        let mut found = Err("its pool or window is missing");
        for range in around.findings.iter() {
            if !matches!(range.kind, Found::Pool | Found::Window) || range.link != device.link {
                continue;
            }
            let free = range.kind == Found::Window
                && !around.findings.iter().any(|kept| set_aside(&kept, &range));
            let at = if free {
                allocate(s, &range, size)
            } else {
                carve(around, &range, size, given)
            };
            found = at.ok_or("its pool or window is too small");
            if found.is_ok() {
                break;
            }
        }
        found?
    };
    if s.reach.tables().usable(at, size, Need::Data) {
        Ok(at)
    } else {
        Err("its pool or window is not all in usable RAM")
    }
}

/// A device: its registers and its area.
pub(crate) struct Shared {
    registers: Registers,
    base: usize,
    size: u32,
    /// When the wait for a reset began.
    began: u64,
}

impl Shared {
    /// A device's registers, with an area of its own. `given` are the areas that other devices
    /// have.
    ///
    /// # Errors
    ///
    /// What is wrong.
    pub(crate) fn new(
        s: &mut State,
        around: &Around<'_>,
        device: &Finding,
        registers: Registers,
        size: u32,
        given: &[(u64, u64)],
    ) -> Result<Self, &'static str> {
        let base = area(s, around, device, size, given)?;
        Ok(Self {
            registers,
            base: usize::try_from(base).map_err(|_| "its area has no address")?,
            size,
            began: 0,
        })
    }

    /// The pointer to a value in the area, if all of it is inside and it is aligned.
    fn at<T>(&self, at: u32) -> Option<*mut T> {
        let end = u64::from(at).checked_add(size_of::<T>() as u64)?;
        let address = self.base.checked_add(usize::try_from(at).ok()?)?;
        let good = end <= self.size.into() && address.is_multiple_of(align_of::<T>());
        good.then(|| ptr::with_exposed_provenance_mut(address))
    }

    /// Loads a number, or 0 from outside the area.
    fn load<T: Default>(&self, at: u32) -> T {
        self.at::<T>(at).map_or_else(T::default, |place| {
            // SAFETY: `area` gave this memory to this device alone, `at` has seen that it is in
            // the area and aligned, and `T` is one of the numbers used below.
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

impl Bus for Shared {
    fn read(&mut self, register: u32) -> u32 {
        self.registers.read(register)
    }

    fn write(&mut self, register: u32, value: u32) {
        self.registers.write(register, value);
    }

    fn base(&self) -> u64 {
        self.base as u64
    }

    fn size(&self) -> u32 {
        self.size
    }

    fn load16(&mut self, at: u32) -> u16 {
        self.load(at)
    }

    fn load32(&mut self, at: u32) -> u32 {
        self.load(at)
    }

    fn store16(&mut self, at: u32, value: u16) {
        self.store(at, value);
    }

    fn store64(&mut self, at: u32, value: u64) {
        self.store(at, value);
    }

    fn get(&mut self, mut at: u32, to: &mut [u8]) {
        // Words where both sides allow it, and single bytes elsewhere.
        let (words, rest) = if at.is_multiple_of(8) {
            to.as_chunks_mut::<8>()
        } else {
            (&mut [][..], to)
        };
        for word in words {
            *word = self.load::<u64>(at).to_ne_bytes();
            at = at.saturating_add(8);
        }
        for byte in rest {
            *byte = self.load(at);
            at = at.saturating_add(1);
        }
    }

    fn put(&mut self, mut at: u32, from: &[u8]) {
        let (words, rest) = if at.is_multiple_of(8) {
            from.as_chunks::<8>()
        } else {
            (&[][..], from)
        };
        for word in words {
            self.store(at, u64::from_ne_bytes(*word));
            at = at.saturating_add(8);
        }
        for byte in rest {
            self.store(at, *byte);
            at = at.saturating_add(1);
        }
    }

    fn clear(&mut self, at: u32, length: u32) {
        let end = at.saturating_add(length);
        for word in (at..end).step_by(8) {
            self.store(word, 0_u64);
        }
    }

    fn barrier(&mut self) {
        // SAFETY: only orders accesses, those to registers among them.
        unsafe { asm!("dmb sy", options(nostack, preserves_flags)) };
    }

    fn pause(&mut self, round: u32) -> bool {
        let (second, start) = (processor::frequency(), processor::now());
        if round == 0 {
            self.began = start;
        }
        if start.saturating_sub(self.began) >= second {
            return false;
        }
        let end = start.saturating_add(second.checked_div(LOOKS).unwrap_or(0));
        // Whoever armed the clock before does so again when it interrupts.
        processor::wake_at(Some(end));
        while processor::now() < end {
            processor::sleep();
        }
        true
    }
}
