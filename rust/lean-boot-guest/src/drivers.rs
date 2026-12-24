// SPDX-License-Identifier: MIT
//! `ConnectController` and `DisconnectController`, with a driver of the test's own.

use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

use lean_boot_uefi::protocols::{DRIVER_BINDING, DriverBinding, Offer, Stop};
use lean_boot_uefi::{Address, Handle, Status};

use crate::guest::{NOWHERE, at, call, handle, read, same};
use crate::handles::{A, B, install, uninstall};

const BY_DRIVER: u32 = 0x10;
const BY_CHILD: u32 = 8;
const GET: u32 = 2;
const EXCLUSIVE: u32 = 0x20;

static STARTS: AtomicU64 = AtomicU64::new(0);
static STOPS: AtomicU64 = AtomicU64::new(0);
/// Not 0 if the driver only says that it stops.
static LIES: AtomicU64 = AtomicU64::new(0);
/// The controller that the driver has a protocol for, if that is not the protocol's handle.
static FOR: AtomicU64 = AtomicU64::new(0);
/// The child that the driver has made of its controller.
static CHILD: AtomicU64 = AtomicU64::new(0);

/// The handle that a binding protocol says is its driver's.
fn driver(binding: Address) -> Handle {
    read::<DriverBinding>(binding).driver
}

fn open(controller: Handle, agent: Handle, to: Handle, attributes: u32) -> Status {
    let mut interface = 0_u64;
    call!(open_protocol(
        controller,
        at(&A),
        at(&raw mut interface),
        agent,
        to,
        attributes
    ))
}

fn close(controller: Handle, agent: Handle, from: Handle) -> Status {
    call!(close_protocol(controller, at(&A), agent, from))
}

/// The driver takes any controller with the protocol `A`.
unsafe extern "efiapi" fn supported(binding: Address, controller: Handle, _: Address) -> Status {
    let agent = driver(binding);
    let status = open(controller, agent, controller, BY_DRIVER);
    if status == Status::SUCCESS {
        let _ = close(controller, agent, controller);
    }
    status
}

unsafe extern "efiapi" fn start(binding: Address, controller: Handle, _: Address) -> Status {
    let agent = driver(binding);
    // It looks first, for no controller.
    let _ = open(controller, agent, 0, GET);
    let status = open(controller, agent, controller, BY_DRIVER);
    if status == Status::SUCCESS {
        STARTS.fetch_add(1, Relaxed);
        let (_, child) = install(0, &B, 7);
        CHILD.store(child, Relaxed);
        let _ = open(controller, agent, child, BY_CHILD);
    }
    status
}

unsafe extern "efiapi" fn stop(
    binding: Address,
    controller: Handle,
    count: u64,
    children: Address,
) -> Status {
    if LIES.load(Relaxed) != 0 {
        return Status::SUCCESS;
    }
    let agent = driver(binding);
    STOPS.fetch_add(1, Relaxed);
    if count == 0 {
        let other = FOR.load(Relaxed);
        return close(
            controller,
            agent,
            if other == 0 { controller } else { other },
        );
    }
    let child = read(children);
    let _ = close(controller, agent, child);
    uninstall(child, &B, 7)
}

/// How often the driver has started and stopped.
pub(crate) fn counts() -> (u64, u64) {
    (STARTS.load(Relaxed), STOPS.load(Relaxed))
}

/// Does something while the driver is there.
pub(crate) fn beside_driver(work: impl FnOnce(Handle)) {
    let mut binding = DriverBinding {
        supported: at(supported as Offer as *const ()),
        start: at(start as Offer as *const ()),
        stop: at(stop as Stop as *const ()),
        version: 0x10,
        padding: 0,
        image: handle(),
        driver: 0,
    };
    let place = at(&raw mut binding);
    let (_, agent) = install(0, &DRIVER_BINDING, place);
    let driver = place.saturating_add(core::mem::offset_of!(DriverBinding, driver) as u64);
    crate::guest::write(driver, agent);
    work(agent);
    same!(uninstall(agent, &DRIVER_BINDING, place), Status::SUCCESS);
}

pub(crate) fn test() {
    let (bad, done) = (Status::INVALID_PARAMETER, Status::SUCCESS);
    let connect = |controller, list, path| call!(connect_controller(controller, list, path, 1));
    let disconnect =
        |controller, driver, child| call!(disconnect_controller(controller, driver, child));
    let (_, controller) = install(0, &A, 1);
    same!(connect(controller, 0, 0), Status::NOT_FOUND);
    same!(connect(77, 0, 0), bad);
    same!(connect(controller, NOWHERE, 0), bad);
    same!(connect(controller, 0, NOWHERE), bad);
    // The longest list, and one that is too long.
    let mut list = [handle(); 34];
    list[32] = 0;
    same!(connect(controller, at(&list), 0), Status::NOT_FOUND);
    list[32] = handle();
    list[33] = 0;
    same!(connect(controller, at(&list), 0), Status::OUT_OF_RESOURCES);
    same!(disconnect(77, 0, 0), bad);
    same!(disconnect(controller, 77, 0), bad);
    same!(disconnect(controller, 0, 77), bad);
    // This program's handle is none of a driver.
    same!(disconnect(controller, handle(), 0), bad);
    same!(disconnect(controller, 0, 0), done);

    beside_driver(|agent| {
        same!(connect(controller, 0, 0), done);
        same!(counts(), (1, 0));
        // It has the controller now, so it does not start again.
        same!(connect(controller, at(&[agent, 0]), 0), Status::NOT_FOUND);
        same!(disconnect(controller, agent, CHILD.load(Relaxed)), done);
        same!(counts(), (1, 2));
        same!(connect(controller, at(&[agent, 0]), 0), done);
        // Who wants it alone gets it after the driver has let go.
        same!(open(controller, handle(), 0, EXCLUSIVE), done);
        same!(counts(), (2, 4));
        same!(close(controller, handle(), 0), done);
        same!(connect(controller, at(&[agent, 0]), 0), done);
        // A driver that says it has stopped and has not is asked once, and keeps it.
        LIES.store(1, Relaxed);
        same!(
            open(controller, handle(), 0, EXCLUSIVE),
            Status::ACCESS_DENIED
        );
        LIES.store(0, Relaxed);
        // The protocol goes only after the driver has let go of it.
        // A driver without all its functions is not called.
        let mut place = 0;
        same!(
            call!(handle_protocol(
                agent,
                at(&DRIVER_BINDING),
                at(&raw mut place)
            )),
            done
        );
        let whole: DriverBinding = read(place);
        crate::guest::write(place, DriverBinding { stop: 0, ..whole });
        let (_, other) = install(0, &A, 1);
        same!(connect(other, 0, 0), Status::NOT_FOUND);
        crate::guest::write(place, whole);
        same!(uninstall(other, &A, 1), done);
        same!(uninstall(controller, &A, 1), done);
        same!(counts(), (3, 6));

        // A driver may have a protocol of one handle for another. The one with the protocol
        // is the one to disconnect.
        let (_, target) = install(0, &A, 1);
        let (_, other) = install(0, &B, 1);
        FOR.store(other, Relaxed);
        same!(open(target, agent, other, BY_DRIVER), done);
        same!((disconnect(other, agent, 0), counts()), (done, (3, 6)));
        same!((disconnect(target, 0, 0), counts()), (done, (3, 7)));
        same!(open(target, agent, other, BY_DRIVER), done);
        same!(open(target, handle(), 0, EXCLUSIVE), done);
        same!(counts(), (3, 8));
        same!(close(target, handle(), 0), done);
        same!(open(target, agent, other, BY_DRIVER), done);
        same!((uninstall(target, &A, 1), counts()), (done, (3, 9)));
        same!(uninstall(other, &B, 1), done);
        FOR.store(0, Relaxed);
    });
}
