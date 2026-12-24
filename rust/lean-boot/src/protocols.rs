// SPDX-License-Identifier: MIT
//! The services on handles and protocols (UEFI 2.11, section 7.3).

use lean_boot::opens::{self, Conflict, Target, Uses};
use lean_boot_handles::{Protocol, Refusal};
use lean_boot_memory::Kind;
use lean_boot_uefi::protocols::DEVICE_PATH;
use lean_boot_uefi::tables::OpenProtocolInformation;
use lean_boot_uefi::{Address, Event, Guid, Handle, Status};

use crate::controllers;
use crate::pointers::Reach;
use crate::services::serve;
use crate::state::{State, with};

/// The longest device path that is accepted, in bytes.
const LONGEST_PATH: u64 = 4096;
/// The most protocols that one call can install.
const MOST_LISTED: usize = 32;

/// A protocol by its GUID.
pub(crate) const fn protocol(guid: Guid) -> Protocol {
    let (a, b) = guid.halves();
    Protocol(a, b)
}

/// The protocol whose GUID is at an address.
fn protocol_at(reach: &Reach, at: Address) -> Result<Protocol, Status> {
    Ok(protocol(reach.load(at)?))
}

/// The status for a protocol that could not be put on a handle.
const fn refused(refusal: Refusal) -> Status {
    match refusal {
        Refusal::Full => Status::OUT_OF_RESOURCES,
        _ => Status::INVALID_PARAMETER,
    }
}

/// The status for a protocol that is not there, where `missing` is that for a good handle.
const fn absent(refusal: Refusal, missing: Status) -> Status {
    match refusal {
        Refusal::Missing => missing,
        _ => Status::INVALID_PARAMETER,
    }
}

/// Puts a protocol on a handle, or on a new one if there is none, and signals who waits for it.
pub(crate) fn install(
    s: &mut State,
    handle: Option<Handle>,
    id: Protocol,
    interface: Address,
) -> Result<Handle, Status> {
    let made = match handle {
        None => s.handles.create(id, interface),
        Some(handle) => s.handles.install(handle, id, interface).map(|()| handle),
    };
    let handle = made.map_err(refused)?;
    s.changes.note(handle);
    let target = Target {
        handle,
        protocol: id,
    };
    match s.watches.note(target) {
        Ok(events) => {
            for event in events {
                // A watch ends with its event, so this one is still there.
                let _ = s.events.signal(event);
            }
            Ok(handle)
        }
        Err(status) => {
            let _ = take(s, handle, id, interface);
            Err(status)
        }
    }
}

/// Takes a protocol from a handle, whoever uses it. The last one closes the handle.
pub(crate) fn take(
    s: &mut State,
    handle: Handle,
    id: Protocol,
    interface: Address,
) -> Result<(), Refusal> {
    s.handles.uninstall(handle, id, interface)?;
    s.watches.gone(Target {
        handle,
        protocol: id,
    });
    if s.handles.is_open(handle) {
        s.changes.note(handle);
    } else {
        s.changes.forget(handle);
    }
    Ok(())
}

/// `InstallProtocolInterface`.
pub(crate) extern "efiapi" fn install_protocol(
    place: Address,
    guid: Address,
    kind: u32,
    interface: Address,
) -> Status {
    serve(|s| {
        let id = protocol_at(&s.reach, guid)?;
        let handle: Handle = s.reach.load(place)?;
        s.reach.can_store::<Handle>(place)?;
        // `EFI_NATIVE_INTERFACE` is the only kind.
        if kind != 0 {
            return Err(Status::INVALID_PARAMETER);
        }
        let handle = install(s, (handle != 0).then_some(handle), id, interface)?;
        s.reach.store(place, handle)
    })
}

/// Whether a protocol is on a handle with this interface.
fn check(s: &mut State, handle: Handle, id: Protocol, interface: Address) -> Result<(), Status> {
    match s.handles.find(handle, id) {
        Ok(found) if found == interface => Ok(()),
        Ok(_) => Err(Status::NOT_FOUND),
        Err(refusal) => Err(absent(refusal, Status::NOT_FOUND)),
    }
}

/// Makes the drivers give a protocol back, so that it can go.
fn release(handle: Handle, id: Protocol, interface: Address) -> Result<(), Status> {
    let target = Target {
        handle,
        protocol: id,
    };
    loop {
        let driver = with(|s| {
            check(s, handle, id, interface)?;
            let mut uses = s.uses.of(target);
            let driver = uses.find(|u| u.attributes & opens::BY_DRIVER != 0);
            Ok::<_, Status>(driver.map(|u| (u.agent, u.controller)))
        })?;
        let Some((agent, controller)) = driver else {
            return Ok(());
        };
        let _ = controllers::disconnect(controller, Some(agent), None);
        let still = with(|s| {
            s.uses.of(target).any(|u| {
                u.attributes & opens::BY_DRIVER != 0
                    && (u.agent, u.controller) == (agent, controller)
            })
        });
        if still {
            return Err(Status::ACCESS_DENIED);
        }
    }
}

/// Whether a protocol has only uses that end without a word when it goes.
fn unused(s: &State, handle: Handle, id: Protocol) -> Result<(), Status> {
    let target = Target {
        handle,
        protocol: id,
    };
    if s.uses.of(target).any(|u| u.attributes & opens::LIGHT == 0) {
        return Err(Status::ACCESS_DENIED);
    }
    Ok(())
}

/// Forgets the uses of a protocol.
fn forget_uses(s: &mut State, handle: Handle, id: Protocol) {
    let target = Target {
        handle,
        protocol: id,
    };
    s.uses.forget(|u| u.target == target);
}

/// Takes protocols from a handle, all or none. No protocol goes until it is sure that every
/// one can, because a handle without protocols is closed for good.
fn uninstall(handle: Handle, pairs: &[(Protocol, Address)]) -> Result<(), Status> {
    let all = |s: &mut State| {
        for (i, &(id, interface)) in pairs.iter().enumerate() {
            check(s, handle, id, interface)?;
            if pairs.iter().take(i).any(|&(other, _)| other == id) {
                return Err(Status::NOT_FOUND);
            }
        }
        Ok(())
    };
    with(all)?;
    let released = pairs
        .iter()
        .try_for_each(|&(id, interface)| release(handle, id, interface));
    // The drivers were called, so everything is looked at again.
    let done = released.and_then(|()| {
        with(|s| {
            all(s)?;
            for &(id, _) in pairs {
                unused(s, handle, id)?;
            }
            for &(id, interface) in pairs {
                forget_uses(s, handle, id);
                take(s, handle, id, interface).map_err(|e| absent(e, Status::NOT_FOUND))?;
            }
            Ok(())
        })
    });
    if done == Err(Status::ACCESS_DENIED) {
        // Drivers that gave way get the controller back.
        let _ = controllers::connect(handle, &[], 0, true);
    }
    done
}

/// `UninstallProtocolInterface`.
pub(crate) extern "efiapi" fn uninstall_protocol(
    handle: Handle,
    guid: Address,
    interface: Address,
) -> Status {
    let mut id = Protocol(0, 0);
    let known = serve(|s| {
        id = protocol_at(&s.reach, guid)?;
        Ok(())
    });
    known
        .done()
        .and_then(|()| uninstall(handle, &[(id, interface)]))
        .into()
}

/// `ReinstallProtocolInterface`.
pub(crate) extern "efiapi" fn reinstall_protocol(
    handle: Handle,
    guid: Address,
    old: Address,
    new: Address,
) -> Status {
    let mut id = Protocol(0, 0);
    let known = serve(|s| {
        id = protocol_at(&s.reach, guid)?;
        check(s, handle, id, old)
    });
    if known != Status::SUCCESS {
        return known;
    }
    let done = release(handle, id, old).and_then(|()| {
        serve(|s| {
            check(s, handle, id, old)?;
            unused(s, handle, id)?;
            let target = Target {
                handle,
                protocol: id,
            };
            // This can fail for want of room, so it comes before the change.
            let events = s.watches.note(target)?;
            let done = s.handles.replace(handle, id, old, new);
            done.map_err(|e| absent(e, Status::NOT_FOUND))?;
            forget_uses(s, handle, id);
            s.changes.note(handle);
            for event in events {
                let _ = s.events.signal(event);
            }
            Ok(())
        })
        .done()
    });
    // The drivers get the controller back, whether they find something new there or not.
    let _ = controllers::connect(handle, &[], 0, true);
    done.into()
}

/// Pairs of a protocol and an interface, up to a zero.
#[derive(Clone, Copy)]
struct List {
    pairs: [(Protocol, Address); MOST_LISTED],
    count: usize,
}

impl List {
    fn read(reach: &Reach, at: Address) -> Result<Self, Status> {
        let mut list = Self {
            pairs: [(Protocol(0, 0), 0); MOST_LISTED],
            count: 0,
        };
        let mut pairs = list.pairs.iter_mut();
        for i in 0_u64.. {
            let place = at.saturating_add(i.saturating_mul(16));
            let guid: Address = reach.load(place)?;
            if guid == 0 {
                return Ok(list);
            }
            let Some(pair) = pairs.next() else { break };
            let interface = reach.load(place.saturating_add(8))?;
            *pair = (protocol_at(reach, guid)?, interface);
            list.count = list.count.saturating_add(1);
        }
        Err(Status::OUT_OF_RESOURCES)
    }

    fn pairs(&self) -> &[(Protocol, Address)] {
        self.pairs.get(..self.count).unwrap_or_default()
    }
}

/// `InstallMultipleProtocolInterfaces`, with the address of its list. Installs all or none.
pub(crate) extern "C" fn install_list(place: Address, list: Address) -> Status {
    serve(|s| {
        let list = List::read(&s.reach, list)?;
        let first: Handle = s.reach.load(place)?;
        s.reach.can_store::<Handle>(place)?;
        let mut handle = (first != 0).then_some(first);
        for (done, &(id, interface)) in list.pairs().iter().enumerate() {
            let same_path = id == protocol(DEVICE_PATH) && path_is_known(s, interface);
            let result = if same_path {
                Err(Status::ALREADY_STARTED)
            } else {
                install(s, handle, id, interface)
            };
            match result {
                Ok(h) => handle = Some(h),
                Err(status) => {
                    let undone = list.pairs().iter().take(done);
                    for &(id, interface) in undone.rev() {
                        let _ = take(s, handle.unwrap_or(0), id, interface);
                    }
                    return Err(status);
                }
            }
        }
        s.reach.store(place, handle.unwrap_or(0))
    })
}

/// Whether some handle has this device path.
fn path_is_known(s: &State, path: Address) -> bool {
    let bytes = |at| path_bytes(&s.reach, at).ok();
    let Some(new) = bytes(path) else { return false };
    let mut entries = s.handles.entries();
    entries.any(|e| e.protocol == protocol(DEVICE_PATH) && bytes(e.interface) == Some(new))
}

/// `UninstallMultipleProtocolInterfaces`, with the address of its list. If one cannot go, all
/// stay.
pub(crate) extern "C" fn uninstall_list(handle: Handle, list: Address) -> Status {
    let mut read = None;
    let known = serve(|s| {
        read = Some(List::read(&s.reach, list)?);
        Ok(())
    });
    let (Status::SUCCESS, Some(list)) = (known, read) else {
        return known;
    };
    let done = uninstall(handle, list.pairs());
    done.map_err(|_| Status::INVALID_PARAMETER).into()
}

/// `HandleProtocol`, which is an old form of `OpenProtocol`.
pub(crate) extern "efiapi" fn handle_protocol(
    handle: Handle,
    guid: Address,
    place: Address,
) -> Status {
    let agent = with(|s| s.images.firmware());
    open_protocol(handle, guid, place, agent, 0, opens::BY_HANDLE)
}

/// `OpenProtocol`.
pub(crate) extern "efiapi" fn open_protocol(
    handle: Handle,
    guid: Address,
    place: Address,
    agent: Handle,
    controller: Handle,
    attributes: u32,
) -> Status {
    let mut asked = None;
    loop {
        let mut driver = None;
        let status = serve(|s| {
            let target = Target {
                handle,
                protocol: protocol_at(&s.reach, guid)?,
            };
            let asks = attributes != opens::TEST;
            if asks {
                s.reach.can_store::<Address>(place)?;
            }
            let interface = match s.handles.find(handle, target.protocol) {
                Ok(interface) => interface,
                Err(e) => {
                    let status = absent(e, Status::UNSUPPORTED);
                    if asks && status == Status::UNSUPPORTED {
                        s.reach.store(place, 0_u64)?;
                    }
                    return Err(status);
                }
            };
            let is_open = |handle| s.handles.is_open(handle);
            Uses::check(target, agent, controller, attributes, is_open)?;
            match s.uses.conflict(target, agent, attributes) {
                Ok(()) => {
                    s.uses.add(target, agent, controller, attributes)?;
                }
                // The interface is given in this case too.
                Err(Conflict::AlreadyStarted) => {
                    s.reach.store(place, interface)?;
                    return Err(Status::ALREADY_STARTED);
                }
                Err(Conflict::Denied) => return Err(Status::ACCESS_DENIED),
                Err(Conflict::Driver(agent, controller)) => {
                    driver = Some((agent, controller));
                    return Err(Status::ACCESS_DENIED);
                }
            }
            if asks {
                s.reach.store(place, interface)?;
            }
            Ok(())
        });
        let Some((agent, controller)) = driver.filter(|_| driver != asked) else {
            // Also if a driver says that it has stopped, and has not.
            return status;
        };
        asked = driver;
        // Whoever wants it alone makes the driver that has it stop.
        if controllers::disconnect(controller, Some(agent), None).is_err() {
            return Status::ACCESS_DENIED;
        }
    }
}

/// `CloseProtocol`.
pub(crate) extern "efiapi" fn close_protocol(
    handle: Handle,
    guid: Address,
    agent: Handle,
    controller: Handle,
) -> Status {
    serve(|s| {
        let target = Target {
            handle,
            protocol: protocol_at(&s.reach, guid)?,
        };
        let known = |h| s.handles.is_open(h);
        if !known(handle) || !known(agent) || (controller != 0 && !known(controller)) {
            return Err(Status::INVALID_PARAMETER);
        }
        let mine =
            |u: &opens::Use| (u.target, u.agent, u.controller) == (target, agent, controller);
        if s.uses.forget(mine) {
            Ok(())
        } else {
            Err(Status::NOT_FOUND)
        }
    })
}

/// Gives a program a block of the pool that holds these values.
fn give<T: Copy>(
    s: &mut State,
    place: Address,
    count_place: Address,
    values: impl Iterator<Item = T> + Clone,
) -> Result<(), Status> {
    s.reach.can_store::<Address>(place)?;
    s.reach.can_store::<u64>(count_place)?;
    let count = values.clone().count() as u64;
    let bytes = count.saturating_mul(size_of::<T>() as u64);
    let block = s.memory.allocate_pool(Kind::BOOT_DATA, bytes)?;
    let mut at = block;
    for value in values {
        s.reach.store(at, value)?;
        at = at.saturating_add(size_of::<T>() as u64);
    }
    s.reach.store(place, block)?;
    s.reach.store(count_place, count)
}

/// Copies what an iterator gives, for use while the state changes.
struct Many<T, const N: usize> {
    values: [Option<T>; N],
}

impl<T: Copy, const N: usize> Many<T, N> {
    fn of(from: impl Iterator<Item = T>) -> Self {
        let mut values = [None; N];
        for (to, value) in values.iter_mut().zip(from) {
            *to = Some(value);
        }
        Self { values }
    }

    fn iter(&self) -> impl Iterator<Item = T> + Clone {
        self.values.iter().flatten().copied()
    }
}

/// `OpenProtocolInformation`.
pub(crate) extern "efiapi" fn open_protocol_information(
    handle: Handle,
    guid: Address,
    place: Address,
    count: Address,
) -> Status {
    serve(|s| {
        let id = protocol_at(&s.reach, guid)?;
        // UEFI names one status for everything that is not there.
        s.handles.find(handle, id).map_err(|_| Status::NOT_FOUND)?;
        let target = Target {
            handle,
            protocol: id,
        };
        let uses = s.uses.of(target).map(OpenProtocolInformation::from);
        let uses = Many::<_, { opens::USES }>::of(uses);
        give(s, place, count, uses.iter())
    })
}

/// `ProtocolsPerHandle`. The block it gives holds pointers, and then what they point to.
pub(crate) extern "efiapi" fn protocols_per_handle(
    handle: Handle,
    place: Address,
    count_place: Address,
) -> Status {
    serve(|s| {
        s.reach.can_store::<Address>(place)?;
        s.reach.can_store::<u64>(count_place)?;
        let mine = |s: &State, i| {
            let entries = s.handles.entries().filter(|e| e.handle == handle);
            entries.map(|e| e.protocol).nth(i)
        };
        let count = s.handles.entries().filter(|e| e.handle == handle).count();
        if count == 0 {
            return Err(Status::INVALID_PARAMETER);
        }
        let pointers = (count as u64).saturating_mul(8);
        let bytes = pointers.saturating_mul(3);
        let block = s.memory.allocate_pool(Kind::BOOT_DATA, bytes)?;
        let (mut pointer, mut guid) = (block, block.saturating_add(pointers));
        for i in 0..count {
            let Some(Protocol(a, b)) = mine(s, i) else {
                break;
            };
            s.reach.store(pointer, guid)?;
            s.reach.store(guid, [a, b])?;
            pointer = pointer.saturating_add(8);
            guid = guid.saturating_add(16);
        }
        s.reach.store(place, block)?;
        s.reach.store(count_place, count as u64)
    })
}

/// `RegisterProtocolNotify`.
pub(crate) extern "efiapi" fn register_protocol_notify(
    guid: Address,
    event: Event,
    place: Address,
) -> Status {
    serve(|s| {
        let id = protocol_at(&s.reach, guid)?;
        s.reach.can_store::<u64>(place)?;
        if !s.events.exists(event) {
            return Err(Status::INVALID_PARAMETER);
        }
        let entries = s.handles.entries().filter(|e| e.protocol == id);
        let key = s.watches.add(id, event, entries.map(|e| e.handle))?;
        s.reach.store(place, key)
    })
}

/// The handles that a search finds, each once and the oldest first.
type Found = Many<Handle, { lean_boot_handles::ENTRIES }>;

/// `ByRegisterNotify`, one of the ways to search.
const BY_NOTIFY: u32 = 1;

/// Searches as `LocateHandle` does. With `BY_NOTIFY` the caller takes the handle from the news
/// when it has given it to the program.
fn search(s: &State, kind: u32, guid: Address, key: Address) -> Result<Found, Status> {
    let handles: Found = match kind {
        // `AllHandles`. A handle comes with the first of its protocols.
        0 => {
            let entries = || s.handles.entries().map(|e| e.handle);
            let first = |(i, h): (usize, Handle)| (!entries().take(i).any(|o| o == h)).then_some(h);
            Many::of(entries().enumerate().filter_map(first))
        }
        BY_NOTIFY => {
            if key == 0 {
                return Err(Status::INVALID_PARAMETER);
            }
            Many::of(core::iter::once(s.watches.next(key)?))
        }
        // `ByProtocol`.
        2 => {
            let id = protocol_at(&s.reach, guid)?;
            let entries = s.handles.entries().filter(|e| e.protocol == id);
            Many::of(entries.map(|e| e.handle))
        }
        _ => return Err(Status::INVALID_PARAMETER),
    };
    if handles.iter().next().is_none() {
        return Err(Status::NOT_FOUND);
    }
    Ok(handles)
}

/// `LocateHandle`.
pub(crate) extern "efiapi" fn locate_handle(
    kind: u32,
    guid: Address,
    key: Address,
    size: Address,
    buffer: Address,
) -> Status {
    serve(|s| {
        let room: u64 = s.reach.load(size)?;
        s.reach.can_store::<u64>(size)?;
        let handles = search(s, kind, guid, key)?;
        let needed = (handles.iter().count() as u64).saturating_mul(8);
        s.reach.store(size, needed)?;
        if room < needed {
            return Err(Status::BUFFER_TOO_SMALL);
        }
        let (places, _) = s.reach.bytes_mut(buffer, needed)?.as_chunks_mut::<8>();
        for (place, handle) in places.iter_mut().zip(handles.iter()) {
            *place = handle.to_le_bytes();
        }
        if kind == BY_NOTIFY {
            s.watches.take_next(key);
        }
        Ok(())
    })
}

/// `LocateHandleBuffer`.
pub(crate) extern "efiapi" fn locate_handle_buffer(
    kind: u32,
    guid: Address,
    key: Address,
    count: Address,
    place: Address,
) -> Status {
    serve(|s| {
        s.reach.can_store::<u64>(count)?;
        s.reach.can_store::<Address>(place)?;
        let handles = search(s, kind, guid, key);
        if handles.is_err() {
            s.reach.store(count, 0_u64)?;
            s.reach.store(place, 0_u64)?;
        }
        give(s, place, count, handles?.iter())?;
        if kind == BY_NOTIFY {
            s.watches.take_next(key);
        }
        Ok(())
    })
}

/// `LocateProtocol`.
pub(crate) extern "efiapi" fn locate_protocol(
    guid: Address,
    registration: Address,
    place: Address,
) -> Status {
    serve(|s| {
        let id = protocol_at(&s.reach, guid)?;
        s.reach.can_store::<Address>(place)?;
        let interface = if registration == 0 {
            let mut entries = s.handles.entries();
            entries.find(|e| e.protocol == id).map(|e| e.interface)
        } else {
            let handles = search(s, BY_NOTIFY, 0, registration)?;
            let handle = handles.iter().next().unwrap_or(0);
            s.watches.take_next(registration);
            s.handles.find(handle, id).ok()
        };
        s.reach.store(place, interface.unwrap_or(0))?;
        interface.map(drop).ok_or(Status::NOT_FOUND)
    })
}

/// The bytes of a device path up to the node that ends all of it, which is included.
pub(crate) fn path_bytes(reach: &Reach, at: Address) -> Result<&[u8], Status> {
    let mut size: u64 = 0;
    loop {
        let node: u32 = reach.load(at.saturating_add(size))?;
        let [kind, sub, low, high] = node.to_le_bytes();
        let length = u64::from(u16::from_le_bytes([low, high]));
        size = size.saturating_add(length);
        if length < 4 || size > LONGEST_PATH {
            return Err(Status::INVALID_PARAMETER);
        }
        if (kind, sub) == (0x7f, 0xff) {
            return reach.bytes(at, size);
        }
    }
}

/// The handle with a protocol whose device path is the longest start of this one, and the
/// address of what follows.
pub(crate) fn locate_path(
    s: &State,
    id: Protocol,
    path: Address,
) -> Result<(Handle, Address), Status> {
    /// Bytes of the node at the end.
    const END: usize = 4;
    let whole = path_bytes(&s.reach, path)?;
    let mut best = None;
    for entry in s.handles.entries() {
        let has = |id| {
            let mut entries = s.handles.entries();
            entries.any(|e| e.handle == entry.handle && e.protocol == id)
        };
        if entry.protocol != protocol(DEVICE_PATH) || !has(id) {
            continue;
        }
        let Ok(own) = path_bytes(&s.reach, entry.interface) else {
            continue;
        };
        let start = own.get(..own.len().saturating_sub(END)).unwrap_or_default();
        let longer = best.is_none_or(|(_, length)| length < start.len());
        if longer && whole.starts_with(start) {
            best = Some((entry.handle, start.len()));
        }
    }
    let (handle, length) = best.ok_or(Status::NOT_FOUND)?;
    Ok((handle, path.saturating_add(length as u64)))
}

/// `LocateDevicePath`.
pub(crate) extern "efiapi" fn locate_device_path(
    guid: Address,
    path_place: Address,
    place: Address,
) -> Status {
    serve(|s| {
        let id = protocol_at(&s.reach, guid)?;
        let path: Address = s.reach.load(path_place)?;
        s.reach.can_store::<Address>(path_place)?;
        s.reach.can_store::<Handle>(place)?;
        let (handle, rest) = locate_path(s, id, path)?;
        s.reach.store(place, handle)?;
        s.reach.store(path_place, rest)
    })
}
