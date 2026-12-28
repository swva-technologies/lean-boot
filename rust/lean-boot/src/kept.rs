// SPDX-License-Identifier: MIT
//! The disk that keeps variables over a restart: finding it, reading it at the start, and saving to
//! it before a change of a lasting variable is answered.
//!
//! The device tree reserves it for the firmware, so no program sees it. It gets memory of a pool that
//! is its own, or it is not used.

use core::fmt::Write;

use lean_boot_device::Kind;
use lean_boot_mapping::PAGE;
use lean_boot_memory::{Kind as Memory, Place};
use lean_boot_runtime::lasting::{self, Room, Saved, Timed, Unused};
use lean_boot_runtime::{Own, Properties};
use lean_boot_tree::{Finding, Findings, Kind as Found};
use lean_boot_uefi::Status;
use lean_boot_variables::{Store, WORDS};
use lean_boot_virtio::disk::{Disk, SMALL};
use lean_boot_virtio::{self as virtio, Bus};

use crate::devices::Refused;
use crate::pointers::Reach;
use crate::registers::{Console, Registers};
use crate::shared::{self, Around, Shared};
use crate::state::State;
use crate::time;
use crate::{runtime, secure_boot};

/// How long a save may take, and reading at the start, in milliseconds.
const PATIENCE: u64 = 5000;

/// The disk.
pub(crate) struct Kept {
    driver: Disk<Shared>,
    saved: Saved,
    room: &'static mut Room,
    /// The address of the device's registers.
    registers: u64,
}

impl Kept {
    /// Resets the device, so that it touches no memory any more.
    pub(crate) fn stop(&mut self) {
        self.driver.stop();
    }

    /// Gives the disk to the runtime part, when boot services have ended.
    pub(crate) fn hand_over(self, own: &mut Own) {
        let Self {
            mut driver,
            saved,
            room,
            registers,
        } = self;
        let area = driver.bus().base();
        own.kept = lean_boot_runtime::Kept {
            registers,
            area,
            base: area,
            room: core::ptr::from_mut(room).expose_provenance() as u64,
            saved,
            failed: false,
        };
    }
}

/// Finds the disk, reads its variables, and then sets those that only the firmware may write.
///
/// A disk that does not fit, or that holds something else, is left alone, and the debug console says why.
///
/// # Errors
///
/// There is no room for the firmware's own variables, even without those of the disk.
pub(crate) fn start(
    s: &mut State,
    around: &Around<'_>,
    stays: Option<(u64, u64)>,
) -> Result<(), Status> {
    s.kept = find(s, around, stays);
    if s.kept.is_some() {
        runtime::forget_own(s.own);
        if runtime::declare(s).is_ok() {
            // Now they can be written as long as the machine runs.
            let place = runtime::properties(s.system);
            return s.reach.store(place, Properties::AFTER_WITH_DISK);
        }
        // What the firmware says of itself must be right, so it goes first.
        let _ = writeln!(Console, "variables not kept: they leave no room");
        if let Some(mut kept) = s.kept.take() {
            kept.stop();
        }
        s.own.variables.start();
    }
    runtime::declare(s)
}

/// Finds the disk, and reads its variables into the store.
fn find(s: &mut State, around: &Around<'_>, stays: Option<(u64, u64)>) -> Option<Kept> {
    let mut disks = around.findings.of(Found::Kept).filter_map(|found| {
        let registers = Registers::map(s.reach.tables(), &found, virtio::EXTENT)?;
        let kind = virtio::kind(|register| registers.read(register));
        (kind == Some(Kind::Disk)).then_some((found, registers))
    });
    let (found, registers) = disks.next()?;
    drop(disks);
    let at = found.start;
    let _ = match open(s, around, stays, &found, registers) {
        Ok(kept) => {
            let used = s.own.variables.space().used;
            let _ = writeln!(Console, "variables at {at:#x}, {used} bytes");
            return Some(kept);
        }
        Err(Refused::Machine(why)) => writeln!(Console, "variables at {at:#x} not used: {why}"),
        Err(Refused::Device(why)) => writeln!(Console, "variables at {at:#x} not used: {why}"),
        Err(Refused::Memory(_)) => writeln!(Console, "variables at {at:#x} not used: no memory"),
    };
    None
}

/// Whether a device has a pool that is fit for this disk, and that no other device names. A window is
/// none, whatever else has its handle.
fn pool(findings: &Findings<'_>, device: &Finding) -> Result<Finding, &'static str> {
    let named = |found: &Finding| device.link != 0 && found.link == device.link;
    let ranges = findings.iter().filter(named);
    let mut ranges = ranges.filter(|f| matches!(f.kind, Found::Pool | Found::Window));
    let pool = match (ranges.next(), ranges.next()) {
        (Some(pool), None) if pool.kind == Found::Pool => pool,
        _ => return Err("it has no pool"),
    };
    let users = findings.iter().filter(named);
    let mut users = users.filter(|f| matches!(f.kind, Found::Virtio | Found::Kept));
    if users.any(|user| user.start != device.start) {
        return Err("another device has its pool too");
    }
    if !lean_boot_device::framed((pool.start, pool.length)) {
        return Err("its pool is too small, or not of whole frames");
    }
    Ok(pool)
}

/// The first address and the length of the pool that the disk has, if it is fit and all of it is in RAM
/// that nothing else has. The memory map says from the start that it stays for the runtime part.
pub(crate) fn pool_to_stay(around: &Around<'_>) -> Option<(u64, u64)> {
    let mut disks = around.findings.of(Found::Kept);
    let pool = disks.find_map(|disk| pool(around.findings, &disk).ok())?;
    let range = (pool.start, pool.length);
    let mut ram = around.findings.of(Found::Memory);
    let inside = ram.any(|ram| lean_boot_device::holds((ram.start, ram.length), range));
    (inside && shared::is_clear(around, &pool)).then_some(range)
}

/// The first address and the pages of the memory that has the registers. `GetMemoryMap` tells of it, so
/// that the runtime part can use them later.
fn around_registers(s: &mut State, registers: u64) -> Result<(u64, u64), &'static str> {
    /// The bytes that an operating system on this processor may give attributes of their own.
    const FRAME: u64 = 0x1_0000;
    let first = registers & !FRAME.wrapping_sub(1);
    let end = registers.saturating_add(virtio::EXTENT);
    let frames = end.saturating_sub(first).div_ceil(FRAME);
    let length = frames.saturating_mul(FRAME);
    if !s.reach.tables().apart(first, length, 1, 1) {
        return Err("its registers are too near to RAM");
    }
    Ok((first, length.div_ceil(PAGE)))
}

/// Memory for the work with the disk, which stays for the runtime part.
fn room(s: &mut State) -> Result<&'static mut Room, Status> {
    let pages = (size_of::<Room>() as u64).div_ceil(PAGE);
    let at = s
        .memory
        .allocate_pages(Place::ANY, Memory::RUNTIME_DATA, pages)?;
    s.reach.keep(at)
}

/// Starts the disk and reads it. After an error it is not used, and the store holds nothing.
fn open(
    s: &mut State,
    around: &Around<'_>,
    stays: Option<(u64, u64)>,
    found: &Finding,
    registers: Registers,
) -> Result<Kept, Refused> {
    let pool = pool(around.findings, found)?;
    let shared = Shared::new(s, around, found, registers, SMALL, &[])?;
    if stays != Some((pool.start, pool.length)) {
        return Err("its pool is not its own".into());
    }
    let mut driver = Disk::start(shared, false)?;
    match load(s, found.start, &mut driver) {
        Ok((saved, room)) => Ok(Kept {
            driver,
            saved,
            room,
            registers: found.start,
        }),
        Err(why) => {
            driver.stop();
            Err(why)
        }
    }
}

/// Reads the disk.
fn load(
    s: &mut State,
    registers: u64,
    driver: &mut Disk<Shared>,
) -> Result<(Saved, &'static mut Room), Refused> {
    lasting::fits(driver)?;
    let (first, pages) = around_registers(s, registers)?;
    let all = secure_boot::list(&s.reach).is_none();
    let room = room(s)?;
    let end = s.clock.after(PATIENCE);
    let wait = || time::doze(&mut s.events, &mut s.clock, &mut s.devices, end);
    let mut disk = Timed(driver, wait);
    let saved = Saved::load(&mut disk, &mut room.copy, &mut s.own.variables, all);
    let saved = saved.map_err(|why| match why {
        Unused::Foreign => "it holds something else",
        Unused::Broken => "it cannot be read",
    })?;
    s.memory.add_registers(first, pages);
    Ok((saved, room))
}

/// Changes the variables, and saves them if a lasting one is another now.
///
/// # Errors
///
/// Those of the change, or the disk has failed. Then the variables are as before, though the disk may
/// have the new ones if it was done too late.
pub(crate) fn change(
    s: &mut State,
    work: impl FnOnce(&mut Store<WORDS>, &Reach) -> Result<(), Status>,
) -> Result<(), Status> {
    let (store, reach) = (&mut s.own.variables, &s.reach);
    let Some(kept) = &mut s.kept else {
        return work(store, reach);
    };
    let end = s.clock.after(PATIENCE);
    let wait = || time::doze(&mut s.events, &mut s.clock, &mut s.devices, end);
    let mut disk = Timed(&mut kept.driver, wait);
    let work = |store: &mut _| work(store, reach);
    lasting::change(
        store,
        kept.room,
        &mut kept.saved,
        work,
        |saved, store, copy| {
            let done = saved.save(&mut disk, store, copy);
            done.inspect_err(|_| {
                let _ = writeln!(Console, "variables not saved: their disk has failed");
            })
        },
    )
}
