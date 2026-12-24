// SPDX-License-Identifier: MIT
//! The boot services on memory and events, and those that fit nowhere else.
//!
//! Each function here is called by a program. It looks at its arguments, borrows the state for
//! what it does, and gives it back before anything is called.

use core::fmt::Write;

use lean_boot::tables::{Access, PAGE};
use lean_boot_memory::{Kind, Place};
use lean_boot_uefi::{Address, Event, Guid, Handle, Status, groups};

use crate::images;
use crate::registers::Console;
use crate::start::{Power, power};
use crate::state::{State, with};
use crate::{system, time};

/// Does the work of a service, and then calls the functions that became due by it.
pub(crate) fn serve(work: impl FnOnce(&mut State) -> Result<(), Status>) -> Status {
    let done = with(|s| {
        // UEFI names no status for a service that is gone.
        if s.ended {
            return Err(Status::UNSUPPORTED);
        }
        work(s)
    });
    time::settle();
    done.into()
}

/// A function that only refuses.
pub(crate) extern "efiapi" fn unsupported() -> Status {
    Status::UNSUPPORTED
}

/// Lets a program put code in pages that it asked for as such (decision D8).
fn open(s: &mut State, start: u64, pages: u64) -> Result<(), Status> {
    let end = start.saturating_add(pages.saturating_mul(PAGE));
    let tables = &mut s.reach.tables;
    let opened = tables
        .divide(start, end)
        .and_then(|()| tables.set(start, end, Some(Access::Open)));
    opened.map_err(|_| Status::OUT_OF_RESOURCES)
}

/// `AllocatePages`.
pub(crate) extern "efiapi" fn allocate_pages(
    mode: u32,
    kind: u32,
    count: u64,
    place: Address,
) -> Status {
    serve(|s| {
        // The place is read only by the modes that use it.
        let address = if mode == 0 { 0 } else { s.reach.load(place)? };
        s.reach.can_store::<u64>(place)?;
        let kind = Kind(kind);
        let at = s
            .memory
            .allocate_pages(Place { mode, address }, kind, count)?;
        if images::is_for_code(kind)
            && let Err(status) = open(s, at, count)
        {
            let _ = s.memory.free_pages(at, count);
            return Err(status);
        }
        s.reach.store(place, at)
    })
}

/// `FreePages`.
pub(crate) extern "efiapi" fn free_pages(start: Address, pages: u64) -> Status {
    serve(|s| images::free_pages(s, start, pages))
}

/// `GetMemoryMap`.
pub(crate) extern "efiapi" fn get_memory_map(
    size_place: Address,
    map: Address,
    key: Address,
    descriptor_size: Address,
    version: Address,
) -> Status {
    serve(|s| {
        let room: u64 = s.reach.load(size_place)?;
        s.reach.can_store::<u64>(size_place)?;
        for (place, needed) in [(key, false), (descriptor_size, true)] {
            if needed || place != 0 {
                s.reach.can_store::<u64>(place)?;
            }
        }
        if version != 0 {
            s.reach.can_store::<u32>(version)?;
        }
        // Without room for the map nothing is written, so the address does not matter then.
        let (_, needed) = s.memory.get_memory_map(&mut []);
        let needed = needed.size as u64;
        let buffer = if room < needed {
            &mut []
        } else {
            s.reach.bytes_mut(map, needed)?
        };
        let (status, info) = s.memory.get_memory_map(buffer);
        s.reach.store(size_place, info.size as u64)?;
        s.reach.store(descriptor_size, info.descriptor as u64)?;
        if key != 0 && status == Status::SUCCESS {
            s.reach.store(key, info.key)?;
        }
        if version != 0 {
            s.reach.store(version, info.version)?;
        }
        status.done()
    })
}

/// `AllocatePool`.
pub(crate) extern "efiapi" fn allocate_pool(kind: u32, size: u64, place: Address) -> Status {
    serve(|s| {
        s.reach.can_store::<Address>(place)?;
        let kind = Kind(kind);
        let block = s.memory.allocate_pool(kind, size)?;
        // A block has whole pages of its own, so it can have an access of its own.
        let pages = size.max(1).div_ceil(PAGE);
        if images::is_for_code(kind)
            && let Err(status) = open(s, block, pages)
        {
            let _ = s.memory.free_pool(block);
            return Err(status);
        }
        s.reach.store(place, block)
    })
}

/// `FreePool`.
pub(crate) extern "efiapi" fn free_pool(block: Address) -> Status {
    serve(|s| {
        // A block of code is an entry of the map of its own, so that entry says how long it is.
        let open = s.reach.tables.access(block) == Some(Access::Open);
        let entry = if open { s.memory.at(block) } else { None };
        s.memory.free_pool(block)?;
        if let Some(entry) = entry {
            let end = entry.start.saturating_add(entry.pages.saturating_mul(PAGE));
            let tables = &mut s.reach.tables;
            let _ = tables.set(entry.start, end, Some(Access::Data));
        }
        Ok(())
    })
}

/// Makes an event and stores it.
fn create(
    kind: u32,
    level: u64,
    function: Address,
    context: Address,
    group: Option<Address>,
    place: Address,
) -> Status {
    serve(|s| {
        s.reach.can_store::<Event>(place)?;
        let group: Option<Guid> = group.map(|at| s.reach.load(at)).transpose()?;
        let is_code = |at| s.reach.is_code(at);
        let made = s
            .events
            .create(kind, level, function, context, group, is_code)?;
        s.reach.store(place, made)
    })
}

/// `CreateEvent`.
pub(crate) extern "efiapi" fn create_event(
    kind: u32,
    level: u64,
    function: Address,
    context: Address,
    place: Address,
) -> Status {
    create(kind, level, function, context, None, place)
}

/// `CreateEventEx`.
pub(crate) extern "efiapi" fn create_event_ex(
    kind: u32,
    level: u64,
    function: Address,
    context: Address,
    group: Address,
    place: Address,
) -> Status {
    let group = (group != 0).then_some(group);
    create(kind, level, function, context, group, place)
}

/// `CloseEvent`.
pub(crate) extern "efiapi" fn close_event(event: Event) -> Status {
    serve(|s| {
        s.events.close(event)?;
        s.watches.end(|e| e == event);
        Ok(())
    })
}

/// `SignalEvent`.
pub(crate) extern "efiapi" fn signal_event(event: Event) -> Status {
    serve(|s| s.events.signal(event))
}

/// `SetTimer`.
pub(crate) extern "efiapi" fn set_timer(event: Event, kind: u32, time: u64) -> Status {
    serve(|s| time::set_timer(s, event, kind, time))
}

/// `CheckEvent`.
pub(crate) extern "efiapi" fn check_event(event: Event) -> Status {
    time::check_event(event)
}

/// `WaitForEvent`. As in EDK II, the place for the index can be left out.
pub(crate) extern "efiapi" fn wait_for_event(count: u64, list: Address, place: Address) -> Status {
    let ready = serve(|s| {
        if place == 0 {
            Ok(())
        } else {
            s.reach.can_store::<u64>(place)
        }
    });
    if ready != Status::SUCCESS {
        return ready;
    }
    let (status, index) = match time::wait(count, list) {
        Ok(index) => (Status::SUCCESS, index),
        Err((Status::UNSUPPORTED, _)) => return Status::UNSUPPORTED,
        Err(refused) => refused,
    };
    if place != 0 {
        let _ = with(|s| s.reach.store(place, index));
    }
    status
}

/// `ExitBootServices`.
pub(crate) extern "efiapi" fn exit_boot_services(image: Handle, key: u64) -> Status {
    system::exit_boot_services(image, key).into()
}

/// `GetNextMonotonicCount`. The count would have to survive a restart, and nothing here does.
pub(crate) extern "efiapi" fn get_next_monotonic_count(place: Address) -> Status {
    serve(|s| {
        s.reach.can_store::<u64>(place)?;
        Err(Status::DEVICE_ERROR)
    })
}

/// `SetWatchdogTimer`. The code and the text are for a log, which there is none of.
pub(crate) extern "efiapi" fn set_watchdog_timer(
    seconds: u64,
    _code: u64,
    _size: u64,
    _data: Address,
) -> Status {
    serve(|s| {
        time::set_watchdog(s, seconds);
        Ok(())
    })
}

/// `CalculateCrc32`.
pub(crate) extern "efiapi" fn calculate_crc32(data: Address, size: u64, place: Address) -> Status {
    serve(|s| {
        if size == 0 {
            return Err(Status::INVALID_PARAMETER);
        }
        let sum = lean_boot::crc32::of(s.reach.bytes(data, size)?);
        s.reach.store(place, sum)
    })
}

/// Says that a program gave a function without a status a range it may not use.
fn say_bad(what: &str, at: Address, length: u64) {
    let _ = writeln!(Console, "{what} with a bad range: {at:#x} +{length:#x}");
}

/// `CopyMem`. If a range is wrong, nothing is copied.
pub(crate) extern "efiapi" fn copy_mem(to: Address, from: Address, length: u64) {
    if length != 0 && with(|s| s.reach.copy(from, to, length)).is_err() {
        say_bad("CopyMem", to, length);
    }
}

/// `SetMem`. If the range is wrong, nothing is set.
pub(crate) extern "efiapi" fn set_mem(at: Address, length: u64, value: u8) {
    let set = |s: &mut State| s.reach.bytes_mut(at, length).map(|bytes| bytes.fill(value));
    if length != 0 && with(set).is_err() {
        say_bad("SetMem", at, length);
    }
}

/// `ResetSystem`. All but a shutdown restart the machine from the beginning. While there are
/// boot services, whoever asked for it is told first. If a function that is told calls this
/// too, only functions of a higher level can still be called, so it comes to an end.
pub(crate) extern "efiapi" fn reset_system(kind: u32, _status: Status, _size: u64, _data: Address) {
    /// `EfiResetShutdown`.
    const SHUTDOWN: u32 = 2;
    if with(|s| {
        if !s.ended {
            s.events.signal_group(groups::RESET_SYSTEM);
        }
        !s.ended
    }) {
        time::settle();
    }
    power(if kind == SHUTDOWN {
        Power::Off
    } else {
        Power::Reset
    });
}
