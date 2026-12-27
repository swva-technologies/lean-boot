// SPDX-License-Identifier: MIT
//! The end of boot services, which ends with the machine turned off.

use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

use lean_boot_uefi::devices::{BLOCK_IO, RANDOM, TEXT_OUTPUT};
use lean_boot_uefi::protocols::DEVICE_PATH;
use lean_boot_uefi::{
    Address, EVENT_EXIT_BOOT_SERVICES, EVENT_NOTIFY_SIGNAL, EVENT_TIMER, Event, Status, groups, tpl,
};

use crate::devices::{handles, protocol};
use crate::guest::{at, call, conclude, handle, read, runtime, same, system, system_at};
use crate::memory::{kind_of, pool};

static BEFORE: AtomicU64 = AtomicU64::new(0);
static AFTER: AtomicU64 = AtomicU64::new(0);
static TICKS: AtomicU64 = AtomicU64::new(0);

/// Adds to the counter at `counter`. The function that comes before the end also allocates, so
/// that the map changes under the caller, once.
unsafe extern "efiapi" fn notified(_: Event, counter: Address) {
    let counter = core::ptr::with_exposed_provenance::<AtomicU64>(counter as usize);
    // SAFETY: the counter is one of the three above.
    let counter = unsafe { &*counter };
    counter.fetch_add(1, Relaxed);
    if core::ptr::eq(counter, &raw const BEFORE) {
        let _ = pool(2, 4097);
    }
}

/// Ends boot services as a boot loader does: with the map's key, and again if it changed.
pub(crate) fn leave() -> Status {
    let mut status = Status::SUCCESS;
    for _ in 0..4 {
        let (_, key) = kind_of(0);
        status = call!(exit_boot_services(handle(), key));
        if status != Status::INVALID_PARAMETER {
            break;
        }
    }
    status
}

pub(crate) fn test() -> Status {
    let function = at(notified as unsafe extern "efiapi" fn(Event, Address) as *const ());
    let (mut before, mut after, mut timer) = (0, 0, 0);
    let made = call!(create_event_ex(
        EVENT_NOTIFY_SIGNAL,
        tpl::CALLBACK,
        function,
        at(&BEFORE),
        at(&groups::BEFORE_EXIT_BOOT_SERVICES),
        at(&raw mut before)
    ));
    same!(made, Status::SUCCESS);
    let made = call!(create_event(
        EVENT_EXIT_BOOT_SERVICES,
        tpl::NOTIFY,
        function,
        at(&AFTER),
        at(&raw mut after)
    ));
    same!(made, Status::SUCCESS);
    let kind = EVENT_TIMER | EVENT_NOTIFY_SIGNAL;
    let made = call!(create_event(
        kind,
        tpl::CALLBACK,
        function,
        at(&TICKS),
        at(&raw mut timer)
    ));
    same!(
        (made, call!(set_timer(timer, 1, 10_000))),
        (Status::SUCCESS, Status::SUCCESS)
    );

    same!(
        crate::faults::hear_of_reset(tpl::CALLBACK, 0),
        Status::SUCCESS
    );

    // Where the status registers of the devices are.
    let mut registers = [0; 6];
    let mut free = registers.iter_mut();
    for guid in [&BLOCK_IO, &TEXT_OUTPUT, &RANDOM] {
        let (found, count) = handles(guid);
        for (handle, place) in found.iter().take(count).zip(&mut free) {
            let path = protocol(*handle, &DEVICE_PATH);
            *place = if path == 0 {
                0
            } else {
                read::<u64>(path + 20) + 0x70
            };
        }
    }
    let running = |wanted: u32| {
        let mut known = registers.iter().filter(|at| **at != 0);
        known.all(|at| read::<u32>(*at) == wanted)
    };
    same!(running(15), true);

    let (_, key) = kind_of(0);
    let bad = Status::INVALID_PARAMETER;
    // An old key, or no program: nothing happens, and nobody is told.
    // A block that is too large for a region takes an entry of the map.
    same!(call!(exit_boot_services(77, key)), bad);
    let (_, block) = pool(2, 4097);
    same!(call!(exit_boot_services(handle(), key)), bad);
    same!((BEFORE.load(Relaxed), AFTER.load(Relaxed)), (0, 0));
    same!(call!(free_pool(block)), Status::SUCCESS);
    // The function that comes first changes the map. The second attempt works.
    let (_, key) = kind_of(0);
    same!(call!(exit_boot_services(handle(), key)), bad);
    same!((BEFORE.load(Relaxed), AFTER.load(Relaxed)), (1, 0));
    let boot = system().boot_services;
    same!(leave(), Status::SUCCESS);
    // The devices have let go of their memory.
    same!(running(0), true);
    same!((BEFORE.load(Relaxed), AFTER.load(Relaxed)), (1, 1));

    // The timer is off, and the services refuse.
    let ticks = TICKS.load(Relaxed);
    for _ in 0..20_000_000_u32 {
        core::hint::spin_loop();
    }
    same!(TICKS.load(Relaxed), ticks);
    same!(boot != 0 && system().boot_services == 0, true);
    same!(
        (system().console_out, system().runtime_services != 0),
        (0, true)
    );
    let mut place = 0_u64;
    same!(
        call!(allocate_pool(2, 1, at(&raw mut place))),
        Status::UNSUPPORTED
    );
    same!(call!(signal_event(timer)), Status::UNSUPPORTED);
    same!(
        call!(exit_boot_services(handle(), key)),
        Status::UNSUPPORTED
    );
    let sum = checksum(system_at(), 120);
    same!(sum, read::<u32>(system_at().saturating_add(16)));
    // Nobody hears of a reset any more.
    let _ = conclude("the end of boot services");
    // SAFETY: turns the machine off.
    unsafe { (runtime().reset_system)(2, Status::SUCCESS, 0, 0) };
    Status::DEVICE_ERROR
}

/// The checksum of a table, with 0 in the place of its own.
pub(crate) fn checksum(at: Address, size: u64) -> u32 {
    let bytes = (0..size).map(|i| {
        if (16..20).contains(&i) {
            0
        } else {
            read::<u8>(at.saturating_add(i))
        }
    });
    !bytes.fold(!0_u32, |sum, byte| {
        (0..8).fold(sum ^ u32::from(byte), |sum, _| {
            if sum & 1 == 1 {
                sum >> 1 ^ 0xedb8_8320
            } else {
                sum >> 1
            }
        })
    })
}
