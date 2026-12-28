// SPDX-License-Identifier: MIT
//! The disk that keeps variables over a restart: finding it, reading it at the start, and saving to
//! it before a change of a lasting variable is answered.
//!
//! The device tree reserves it for the firmware, so no program sees it. It gets memory of a pool that
//! is its own, or it is not used.

use core::fmt::Write;

use lean_boot::events::Events;
use lean_boot::lasting::{Medium, SIZE, Saved, Unused};
use lean_boot::virtio::disk::{Disk, SMALL, Transfer, Work};
use lean_boot::virtio::{self, Progress};
use lean_boot::volumes::Broken;
use lean_boot_device::Kind;
use lean_boot_mapping::PAGE;
use lean_boot_memory::{Kind as Memory, Place};
use lean_boot_tree::{Finding, Findings, Kind as Found};
use lean_boot_uefi::Status;
use lean_boot_variables::{Store, WORDS};

use crate::devices::{Devices, Refused};
use crate::registers::{Console, Registers};
use crate::shared::{Around, Shared};
use crate::state::State;
use crate::time::{self, Clock};
use crate::{runtime, secure_boot};

/// How long a save may take, and reading at the start, in milliseconds.
const PATIENCE: u64 = 5000;

/// The disk.
pub(crate) struct Kept {
    driver: Disk<Shared>,
    saved: Saved,
    room: &'static mut Room,
}

impl Kept {
    /// Resets the device, so that it touches no memory any more.
    pub(crate) fn stop(&mut self) {
        self.driver.stop();
    }
}

/// Memory for the work with the disk. A guest without one has none.
pub(crate) struct Room {
    /// For a copy of the variables as it is on the disk.
    copy: [u64; WORDS],
    /// For the store as it was before a change.
    before: [u64; WORDS],
}

/// The disk while something is done with it that has to be over at some time.
struct Hold<'s> {
    events: &'s mut Events,
    clock: &'s mut Clock,
    devices: &'s mut Devices,
    driver: &'s mut Disk<Shared>,
    end: u64,
}

impl Hold<'_> {
    /// Does something from a byte on, and sleeps for short times until it is done. The device gives no
    /// interrupt.
    fn carry_out(&mut self, at: u64, length: usize, mut work: Work<'_>) -> Result<(), Broken> {
        let first = at.checked_div(self.driver.block_size().into());
        let first = first.ok_or(Broken)?;
        let checked = self.driver.check(first, length as u64);
        checked.map_err(|_| Broken)?;
        let mut transfer = Transfer::new(first);
        loop {
            match self.driver.advance(&mut transfer, &mut work) {
                Progress::Done => return Ok(()),
                Progress::Failed => return Err(Broken),
                Progress::Waiting => {}
            }
            if !time::doze(self.events, self.clock, self.devices, self.end) {
                // Its memory is not touched again before it has let go of it.
                self.driver.stop();
                return Err(Broken);
            }
        }
    }
}

impl Medium for Hold<'_> {
    fn read(&mut self, at: u64, to: &mut [u8]) -> Result<(), Broken> {
        self.carry_out(at, to.len(), Work::Read(to))
    }

    fn write(&mut self, at: u64, from: &[u8]) -> Result<(), Broken> {
        self.carry_out(at, from.len(), Work::Write(from))
    }

    fn flush(&mut self) -> Result<(), Broken> {
        self.carry_out(0, 0, Work::Flush)
    }
}

/// Finds the disk, reads its variables, and then sets those that only the firmware may write.
///
/// A disk that does not fit, or that holds something else, is left alone, and the debug console says why.
///
/// # Errors
///
/// There is no room for the firmware's own variables, even without those of the disk.
pub(crate) fn start(s: &mut State, around: &Around<'_>) -> Result<(), Status> {
    s.kept = find(s, around);
    if s.kept.is_some() {
        runtime::forget_own(s.own);
        if runtime::declare(s).is_ok() {
            return Ok(());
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
fn find(s: &mut State, around: &Around<'_>) -> Option<Kept> {
    let mut disks = around.findings.of(Found::Kept).filter_map(|found| {
        let registers = Registers::map(s.reach.tables(), &found, virtio::EXTENT)?;
        let kind = virtio::kind(|register| registers.read(register));
        (kind == Some(Kind::Disk)).then_some((found, registers))
    });
    let (found, registers) = disks.next()?;
    drop(disks);
    let at = found.start;
    let _ = match open(s, around, &found, registers) {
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
fn pool(findings: &Findings<'_>, device: &Finding) -> Result<(), &'static str> {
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
    Ok(())
}

/// Memory for the work with the disk, which stays until boot services end.
fn room(s: &mut State) -> Result<&'static mut Room, Status> {
    let pages = (size_of::<Room>() as u64).div_ceil(PAGE);
    let at = s
        .memory
        .allocate_pages(Place::ANY, Memory::BOOT_DATA, pages)?;
    s.reach.keep(at)
}

/// Starts the disk and reads it. After an error it is not used, and the store holds nothing.
fn open(
    s: &mut State,
    around: &Around<'_>,
    found: &Finding,
    registers: Registers,
) -> Result<Kept, Refused> {
    pool(around.findings, found)?;
    let shared = Shared::new(s, around, found, registers, SMALL, &[])?;
    let mut driver = Disk::start(shared, false)?;
    let all = secure_boot::list(&s.reach).is_none();
    let bytes = driver.blocks().saturating_mul(driver.block_size().into());
    let unfit = if driver.read_only() || !driver.flushes() {
        Some("it cannot be written, or not flushed")
    } else if bytes < SIZE {
        Some("it is too small")
    } else {
        None
    };
    let loaded = unfit.map_or(Ok(()), Err).and_then(|()| {
        let room = room(s).map_err(|_| "there is no memory for it")?;
        let mut hold = Hold {
            end: s.clock.after(PATIENCE),
            events: &mut s.events,
            clock: &mut s.clock,
            devices: &mut s.devices,
            driver: &mut driver,
        };
        let store = &mut s.own.variables;
        let saved = Saved::load(&mut hold, &mut room.copy, store, all);
        let saved = saved.map_err(|why| match why {
            Unused::Foreign => "it holds something else",
            Unused::Broken => "it cannot be read",
        })?;
        Ok((saved, room))
    });
    match loaded {
        Ok((saved, room)) => Ok(Kept {
            driver,
            saved,
            room,
        }),
        Err(why) => {
            driver.stop();
            Err(why.into())
        }
    }
}

/// Changes the variables, and saves them if a lasting one is another now.
///
/// # Errors
///
/// Those of the change, or the disk has failed. Then the variables are as before, though the disk may
/// have the new ones if it was done too late.
pub(crate) fn change(
    s: &mut State,
    work: impl FnOnce(&mut State) -> Result<(), Status>,
) -> Result<(), Status> {
    let Some(kept) = &mut s.kept else {
        return work(s);
    };
    let before = &mut kept.room.before;
    before.copy_from_slice(s.own.variables.words());
    work(s)?;
    let Some(kept) = &mut s.kept else {
        return Ok(());
    };
    let Room { copy, before } = &mut *kept.room;
    let (before, store) = (Store::within(before), &mut s.own.variables);
    if kept.saved.same(before, store) {
        return Ok(());
    }
    let mut hold = Hold {
        end: s.clock.after(PATIENCE),
        events: &mut s.events,
        clock: &mut s.clock,
        devices: &mut s.devices,
        driver: &mut kept.driver,
    };
    let saved = kept.saved.save(&mut hold, store, copy);
    saved.map_err(|Broken| {
        store.words().copy_from_slice(before.words());
        let _ = writeln!(Console, "variables not saved: their disk has failed");
        Status::DEVICE_ERROR
    })
}
