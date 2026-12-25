// SPDX-License-Identifier: MIT
//! `EFI_BLOCK_IO_PROTOCOL` (UEFI 2.11, section 13.9), of disks and of partitions.

use core::mem::offset_of;

use lean_boot::events::Events;
use lean_boot::virtio::Progress;
use lean_boot::virtio::disk::{Disk, Transfer, Work};
use lean_boot::volumes::{Blocks, Broken};
use lean_boot_device::Refusal;
use lean_boot_uefi::devices::{BlockIo, Media};
use lean_boot_uefi::{Address, Status};

use crate::devices::{Devices, publish};
use crate::filesystems;
use crate::services::serve;
use crate::shared::Shared;
use crate::state::State;
use crate::time::{self, Clock};

/// The number of what is in a drive. Nothing can be taken out of one, so it never changes.
const MEDIA: u32 = 0;
/// How long a disk may do nothing while it has work, in milliseconds.
const PATIENCE: u64 = 10_000;

/// Blocks that programs see as a disk of its own: a disk, or a partition.
#[derive(Clone, Copy)]
pub(crate) struct Part {
    /// The address of its protocol, by which a program names it.
    pub(crate) interface: Address,
    /// The place of the disk.
    pub(crate) disk: usize,
    /// The first block.
    pub(crate) first: u64,
    /// How many there are.
    pub(crate) blocks: u64,
}

/// The protocol of a disk or a partition, and what it refers to.
#[repr(C)]
#[derive(Clone, Copy)]
struct Published {
    interface: BlockIo,
    media: Media,
}

/// Makes the protocol of a disk, or of so many blocks of it, and gives its address.
pub(crate) fn make(
    s: &mut State,
    disk: &Shown,
    partition: bool,
    blocks: u64,
) -> Result<Address, Status> {
    let media = Media {
        id: MEDIA,
        removable: 0,
        present: 1,
        partition: partition.into(),
        read_only: disk.read_only.into(),
        write_caching: disk.flushes.into(),
        padding: [0; 3],
        block_size: disk.block_size,
        // Data is copied, so any address does.
        alignment: 0,
        padding_2: 0,
        last_block: blocks.saturating_sub(1),
        lowest_aligned: 0,
        blocks_per_physical: 0,
        transfer_granularity: 0,
    };
    let interface = BlockIo {
        revision: BlockIo::REVISION,
        media: 0,
        reset,
        read,
        write,
        flush,
    };
    // Both are one block of memory, so that a partition that goes can give it back.
    let at = publish(s, Published { interface, media })?;
    let media = at.saturating_add(offset_of!(Published, media) as u64);
    s.reach.store(at, BlockIo { media, ..interface })?;
    Ok(at)
}

/// What programs are told of a disk.
#[derive(Clone, Copy)]
pub(crate) struct Shown {
    pub(crate) block_size: u32,
    pub(crate) blocks: u64,
    read_only: bool,
    flushes: bool,
}

impl Shown {
    /// That of this disk.
    pub(crate) const fn of(disk: &Disk<Shared>) -> Self {
        Self {
            block_size: disk.block_size(),
            blocks: disk.blocks(),
            read_only: disk.read_only(),
            flushes: disk.flushes(),
        }
    }
}

/// The disk or the partition that has this protocol.
fn find(s: &State, this: Address) -> Result<Part, Status> {
    let disks = (0..).zip(&s.devices.disks).filter_map(|(place, disk)| {
        let disk = disk.as_ref()?;
        Some(Part {
            interface: disk.interface,
            disk: place,
            first: 0,
            blocks: disk.driver.blocks(),
        })
    });
    let mut all = disks.chain(s.volumes.parts.iter().flatten().map(|known| known.part));
    let found = all.find(|part| part.interface == this);
    found.ok_or(Status::INVALID_PARAMETER)
}

/// A disk, with what it takes to wait for it.
pub(crate) struct Drive<'s> {
    pub(crate) events: &'s mut Events,
    pub(crate) clock: &'s mut Clock,
    pub(crate) devices: &'s mut Devices,
    /// The place of the disk.
    pub(crate) place: usize,
    /// Whether a read of blocks that are there has failed.
    pub(crate) failed: bool,
}

impl Drive<'_> {
    /// The driver of the disk.
    fn driver(&self) -> Result<&Disk<Shared>, Status> {
        let disk = self.devices.disks.get(self.place).and_then(Option::as_ref);
        disk.map(|d| &d.driver).ok_or(Status::INVALID_PARAMETER)
    }

    /// Has the disk do something, and sleeps while it does its part. What is asked for was
    /// checked.
    fn carry_out(&mut self, first: u64, mut work: Work<'_>) -> Result<(), Status> {
        let mut transfer = Transfer::new(first);
        let (mut end, mut seen) = (self.clock.after(PATIENCE), 0);
        loop {
            let disk = self.devices.disks.get_mut(self.place);
            let disk = disk.and_then(Option::as_mut);
            let disk = disk.ok_or(Status::INVALID_PARAMETER)?;
            match disk.driver.advance(&mut transfer, &mut work) {
                Progress::Done => return Ok(()),
                Progress::Failed => return Err(Status::DEVICE_ERROR),
                Progress::Waiting => {}
            }
            if transfer.completed() != seen {
                (end, seen) = (self.clock.after(PATIENCE), transfer.completed());
            }
            if !time::nap(self.events, self.clock, self.devices, end) {
                // Its memory is not touched again before it has let go of it.
                let disk = self.devices.disks.get_mut(self.place);
                if let Some(disk) = disk.and_then(Option::as_mut) {
                    disk.driver.stop();
                }
                return Err(Status::DEVICE_ERROR);
            }
        }
    }
}

impl Blocks for Drive<'_> {
    fn block_size(&self) -> u32 {
        self.driver().map_or(0, Disk::block_size)
    }

    fn blocks(&self) -> u64 {
        self.driver().map_or(0, Disk::blocks)
    }

    fn read(&mut self, first: u64, to: &mut [u8]) -> Result<(), Broken> {
        let driver = self.driver().map_err(|_| Broken)?;
        let checked = driver.check(first, to.len() as u64);
        checked.map_err(|_| Broken)?;
        let done = self.carry_out(first, Work::Read(to));
        self.failed |= done.is_err();
        done.map_err(|_| Broken)
    }
}

/// Reads or writes blocks. As in EDK II, nothing is wrong with doing nothing.
fn transfer(
    this: Address,
    media: u32,
    first: u64,
    size: u64,
    data: Address,
    writes: bool,
) -> Status {
    serve(|s| {
        let part = find(s, this)?;
        if size == 0 {
            return Ok(());
        }
        if media != MEDIA {
            return Err(Status::MEDIA_CHANGED);
        }
        let State {
            reach,
            events,
            clock,
            devices,
            volumes,
            ..
        } = s;
        let mut drive = Drive {
            events,
            clock,
            devices,
            place: part.disk,
            failed: false,
        };
        let driver = drive.driver()?;
        if writes && driver.read_only() {
            return Err(Status::WRITE_PROTECTED);
        }
        // A partition is inside its disk.
        let checked = lean_boot_device::check(part.blocks, driver.block_size(), first, size);
        checked.map_err(|refusal| match refusal {
            Refusal::Size => Status::BAD_BUFFER_SIZE,
            Refusal::Outside => Status::INVALID_PARAMETER,
        })?;
        let first = part.first.saturating_add(first);
        if writes {
            let data = reach.bytes(data, size)?;
            volumes.changed(part.disk);
            drive.carry_out(first, Work::Write(data))
        } else {
            drive.carry_out(first, Work::Read(reach.bytes_mut(data, size)?))
        }
    })
}

/// `ReadBlocks`.
extern "efiapi" fn read(this: Address, media: u32, first: u64, size: u64, data: Address) -> Status {
    transfer(this, media, first, size, data, false)
}

/// `WriteBlocks`.
extern "efiapi" fn write(
    this: Address,
    media: u32,
    first: u64,
    size: u64,
    data: Address,
) -> Status {
    transfer(this, media, first, size, data, true)
}

/// `FlushBlocks`. A disk without a cache has nothing to do. A program that has written a partition
/// table is done with it now, so the partitions are looked for again.
extern "efiapi" fn flush(this: Address) -> Status {
    let done = serve(|s| {
        let place = find(s, this)?.disk;
        let State {
            events,
            clock,
            devices,
            ..
        } = s;
        let mut drive = Drive {
            events,
            clock,
            devices,
            place,
            failed: false,
        };
        if drive.driver()?.flushes() {
            drive.carry_out(0, Work::Flush)
        } else {
            Ok(())
        }
    });
    if done == Status::SUCCESS {
        filesystems::look_again();
    }
    done
}

/// `Reset`, which brings a disk back that did not answer.
extern "efiapi" fn reset(this: Address, _extended: u8) -> Status {
    serve(|s| {
        let place = find(s, this)?.disk;
        let found = s.devices.disks.get_mut(place).and_then(Option::as_mut);
        let driver = &mut found.ok_or(Status::INVALID_PARAMETER)?.driver;
        driver.restart().map_err(|_| Status::DEVICE_ERROR)
    })
}
