// SPDX-License-Identifier: MIT
//! `ConnectController` and `DisconnectController`: drivers that programs have installed.
//!
//! The firmware installs no driver of its own this way. EBBR leaves out the protocols that
//! override the order of drivers, so it is the caller's list and then the drivers' versions.

use lean_boot::opens;
use lean_boot_uefi::protocols::{DRIVER_BINDING, DriverBinding};
use lean_boot_uefi::{Address, Handle, Status};

use crate::protocols::protocol;
use crate::services::serve;
use crate::state::{State, with};
use crate::{calls, filesystems};

/// The most drivers, or children of a controller, that are looked at.
const MOST: usize = 32;
/// How far below a controller its children are connected.
const DEEPEST: u32 = 8;

/// Handles in a fixed number of places. Those that do not fit are left out.
#[derive(Clone, Copy)]
struct Handles {
    handles: [Handle; MOST],
    count: usize,
}

impl Handles {
    const fn new() -> Self {
        Self {
            handles: [0; MOST],
            count: 0,
        }
    }

    /// Adds a handle, unless it is there.
    fn add(&mut self, handle: Handle) {
        if self.list().contains(&handle) {
            return;
        }
        if let Some(place) = self.handles.get_mut(self.count) {
            *place = handle;
            self.count = self.count.saturating_add(1);
        }
    }

    fn of(handles: impl Iterator<Item = Handle>) -> Self {
        let mut all = Self::new();
        for handle in handles {
            all.add(handle);
        }
        all
    }

    fn list(&self) -> &[Handle] {
        self.handles.get(..self.count).unwrap_or_default()
    }
}

/// A driver's binding protocol, and where it is.
fn binding(s: &mut State, driver: Handle) -> Option<(Address, DriverBinding)> {
    let at = s.handles.find(driver, protocol(DRIVER_BINDING)).ok()?;
    let binding: DriverBinding = s.reach.load(at).ok()?;
    let functions = [binding.supported, binding.start, binding.stop];
    functions
        .iter()
        .all(|&f| s.reach.is_code(f))
        .then_some((at, binding))
}

/// The children that a driver has made of a controller.
fn children(s: &State, driver: Handle, controller: Handle) -> Handles {
    let uses = s.uses.iter().filter(|u| {
        u.attributes & opens::BY_CHILD != 0 && u.agent == driver && u.target.handle == controller
    });
    Handles::of(uses.map(|u| u.controller))
}

/// Connects drivers to a controller, those of the list first. Its children too, if asked.
pub(crate) fn connect(
    controller: Handle,
    first: &[Handle],
    path: Address,
    recursive: bool,
) -> Result<(), Status> {
    let depth = if recursive { DEEPEST } else { 0 };
    connect_below(controller, first, path, depth)
}

fn connect_below(
    controller: Handle,
    first: &[Handle],
    path: Address,
    depth: u32,
) -> Result<(), Status> {
    let mut drivers = with(|s| {
        if !s.handles.is_open(controller) {
            return Err(Status::INVALID_PARAMETER);
        }
        let mut drivers = Handles::of(first.iter().copied());
        let entries = s.handles.entries();
        let all = entries.filter(|e| e.protocol == protocol(DRIVER_BINDING));
        let mut others = Handles::of(all.map(|e| e.handle));
        // The one with the highest version comes next, and of two the one with the lower handle.
        loop {
            let left = others.handles.iter_mut().filter(|d| **d != 0);
            let rank = |d: &&mut Handle| {
                let version = binding(s, **d).map(|(_, b)| b.version);
                (version, core::cmp::Reverse(**d))
            };
            let Some(next) = left.max_by_key(rank) else {
                break;
            };
            drivers.add(core::mem::take(next));
        }
        Ok(drivers)
    })?;
    let mut any = false;
    // After each start the drivers before it are asked again, because there may be more for
    // them to use. Each is started once.
    'again: loop {
        for place in &mut drivers.handles {
            let Some((at, b)) = with(|s| binding(s, *place)) else {
                continue;
            };
            if calls::offer(b.supported, at, controller, path) != Status::SUCCESS {
                continue;
            }
            *place = 0;
            if calls::offer(b.start, at, controller, path) == Status::SUCCESS {
                any = true;
                continue 'again;
            }
        }
        break;
    }
    if let Some(depth) = depth.checked_sub(1) {
        let below = with(|s| {
            let uses = s
                .uses
                .iter()
                .filter(|u| u.attributes & opens::BY_CHILD != 0 && u.target.handle == controller);
            Handles::of(uses.map(|u| u.controller))
        });
        for &child in below.list() {
            let _ = connect_below(child, &[], 0, depth);
        }
    }
    // An empty path asks for no child, so there is nothing that is missing.
    let nothing_asked =
        path != 0 && with(|s| s.reach.load::<u32>(path)).is_ok_and(|node| node & 0xffff == 0xff7f);
    if any || nothing_asked {
        Ok(())
    } else {
        Err(Status::NOT_FOUND)
    }
}

/// `ConnectController`.
pub(crate) extern "efiapi" fn connect_controller(
    controller: Handle,
    list: Address,
    path: Address,
    recursive: u8,
) -> Status {
    let mut first = Handles::new();
    let known = serve(|s| {
        if path != 0 {
            crate::protocols::path_bytes(&s.reach, path)?;
        }
        if list == 0 {
            return Ok(());
        }
        // After as many as there is room for, the end still has to come.
        for i in 0..=MOST as u64 {
            let handle = s.reach.load(list.saturating_add(i.saturating_mul(8)))?;
            if handle == 0 {
                return Ok(());
            }
            if i == MOST as u64 {
                break;
            }
            first.add(handle);
        }
        Err(Status::OUT_OF_RESOURCES)
    });
    // Programs that write partition tables ask for this afterwards.
    filesystems::look_again();
    known
        .done()
        .and_then(|()| connect(controller, first.list(), path, recursive != 0))
        .into()
}

/// Makes drivers stop using a controller: all, or one of them; with all its children, or for
/// one child alone.
pub(crate) fn disconnect(
    controller: Handle,
    driver: Option<Handle>,
    child: Option<Handle>,
) -> Result<(), Status> {
    let drivers = with(|s| {
        let known = |h| s.handles.is_open(h);
        if ![Some(controller), driver, child]
            .into_iter()
            .flatten()
            .all(known)
        {
            return Err(Status::INVALID_PARAMETER);
        }
        if driver.is_some_and(|d| s.handles.find(d, protocol(DRIVER_BINDING)).is_err()) {
            return Err(Status::INVALID_PARAMETER);
        }
        // Whoever has a protocol of the handle as a driver, for whatever controller it says.
        let mine = s.uses.iter().filter(|u| {
            u.attributes & opens::BY_DRIVER != 0
                && u.target.handle == controller
                && driver.is_none_or(|d| d == u.agent)
        });
        Ok(Handles::of(mine.map(|u| u.agent)))
    })?;
    let (mut any, mut failed) = (false, false);
    for &agent in drivers.list() {
        let Some((at, b)) = with(|s| binding(s, agent)) else {
            failed = true;
            continue;
        };
        let all = with(|s| children(s, agent, controller));
        let one = child.map(|c| [c]);
        let stopped = match &one {
            Some([c]) if !all.list().contains(c) => continue,
            Some(one) => one.as_slice(),
            None => all.list(),
        };
        let mut good =
            stopped.is_empty() || calls::stop(b.stop, at, controller, stopped) == Status::SUCCESS;
        // The driver lets go of the controller with its last child.
        if good && stopped.len() == all.count {
            good = calls::stop(b.stop, at, controller, &[]) == Status::SUCCESS;
        }
        any |= good;
        failed |= !good;
    }
    // It is a success if one of them has stopped, or none had to.
    if failed && !any {
        Err(Status::DEVICE_ERROR)
    } else {
        Ok(())
    }
}

/// `DisconnectController`.
pub(crate) extern "efiapi" fn disconnect_controller(
    controller: Handle,
    driver: Handle,
    child: Handle,
) -> Status {
    let named = |handle| (handle != 0).then_some(handle);
    serve(|_| Ok(()))
        .done()
        .and_then(|()| disconnect(controller, named(driver), named(child)))
        .into()
}
