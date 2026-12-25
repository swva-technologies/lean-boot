// SPDX-License-Identifier: MIT
//! `EFI_BLOCK_IO_PROTOCOL` (UEFI 2.11, section 13.9).

use lean_boot::virtio::Progress;
use lean_boot::virtio::disk::{Disk, Transfer, Work};
use lean_boot_device::Refusal;
use lean_boot_uefi::devices::{BlockIo, Media};
use lean_boot_uefi::{Address, Status};

use crate::devices::publish;
use crate::services::serve;
use crate::shared::Shared;
use crate::state::State;
use crate::time;

/// The number of what is in a drive. Nothing can be taken out of one, so it never changes.
const MEDIA: u32 = 0;
/// How long a disk may do nothing while it has work, in milliseconds.
const PATIENCE: u64 = 10_000;

/// Makes the protocol of a disk, and gives its address.
pub(crate) fn make(s: &mut State, disk: &Disk<Shared>) -> Result<Address, Status> {
    let media = Media {
        id: MEDIA,
        removable: 0,
        present: 1,
        partition: 0,
        read_only: disk.read_only().into(),
        write_caching: disk.flushes().into(),
        padding: [0; 3],
        block_size: disk.block_size(),
        // Data is copied, so any address does.
        alignment: 0,
        padding_2: 0,
        last_block: disk.blocks().saturating_sub(1),
        lowest_aligned: 0,
        blocks_per_physical: 0,
        transfer_granularity: 0,
    };
    let media = publish(s, media)?;
    let interface = BlockIo {
        revision: BlockIo::REVISION,
        media,
        reset,
        read,
        write,
        flush,
    };
    publish(s, interface)
}

/// The place of the disk that has this protocol.
fn disk(s: &State, this: Address) -> Result<usize, Status> {
    let mut disks = s.devices.disks.iter();
    let place = disks.position(|disk| disk.as_ref().is_some_and(|d| d.interface == this));
    place.ok_or(Status::INVALID_PARAMETER)
}

/// What a program asks for, with the address and the size of its data.
enum Request {
    Read(Address, u64),
    Write(Address, u64),
    Flush,
}

/// Has a disk do something, and sleeps while it does its part.
fn carry_out(s: &mut State, place: usize, first: u64, request: &Request) -> Result<(), Status> {
    let State {
        reach,
        events,
        clock,
        devices,
        ..
    } = s;
    let mut work = match *request {
        Request::Read(data, size) => Work::Read(reach.bytes_mut(data, size)?),
        Request::Write(data, size) => Work::Write(reach.bytes(data, size)?),
        Request::Flush => Work::Flush,
    };
    let mut transfer = Transfer::new(first);
    let (mut end, mut seen) = (clock.after(PATIENCE), 0);
    loop {
        let disk = devices.disks.get_mut(place).and_then(Option::as_mut);
        let disk = disk.ok_or(Status::INVALID_PARAMETER)?;
        match disk.driver.advance(&mut transfer, &mut work) {
            Progress::Done => return Ok(()),
            Progress::Failed => return Err(Status::DEVICE_ERROR),
            Progress::Waiting => {}
        }
        if transfer.completed() != seen {
            (end, seen) = (clock.after(PATIENCE), transfer.completed());
        }
        if !time::nap(events, clock, devices, end) {
            // Its memory is not touched again before it has let go of it.
            if let Some(disk) = devices.disks.get_mut(place).and_then(Option::as_mut) {
                disk.driver.stop();
            }
            return Err(Status::DEVICE_ERROR);
        }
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
        let place = disk(s, this)?;
        if size == 0 {
            return Ok(());
        }
        if media != MEDIA {
            return Err(Status::MEDIA_CHANGED);
        }
        let found = s.devices.disks.get(place).and_then(Option::as_ref);
        let driver = &found.ok_or(Status::INVALID_PARAMETER)?.driver;
        if writes && driver.read_only() {
            return Err(Status::WRITE_PROTECTED);
        }
        driver.check(first, size).map_err(|refusal| match refusal {
            Refusal::Size => Status::BAD_BUFFER_SIZE,
            Refusal::Outside => Status::INVALID_PARAMETER,
        })?;
        let request = if writes {
            Request::Write(data, size)
        } else {
            Request::Read(data, size)
        };
        carry_out(s, place, first, &request)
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

/// `FlushBlocks`. A disk without a cache has nothing to do.
extern "efiapi" fn flush(this: Address) -> Status {
    serve(|s| {
        let place = disk(s, this)?;
        let found = s.devices.disks.get(place).and_then(Option::as_ref);
        if found.is_some_and(|disk| disk.driver.flushes()) {
            carry_out(s, place, 0, &Request::Flush)
        } else {
            Ok(())
        }
    })
}

/// `Reset`, which brings a disk back that did not answer.
extern "efiapi" fn reset(this: Address, _extended: u8) -> Status {
    serve(|s| {
        let place = disk(s, this)?;
        let found = s.devices.disks.get_mut(place).and_then(Option::as_mut);
        let driver = &mut found.ok_or(Status::INVALID_PARAMETER)?.driver;
        driver.restart().map_err(|_| Status::DEVICE_ERROR)
    })
}
