// SPDX-License-Identifier: MIT
//! Parts that must end the machine: accesses that the page permissions of a program forbid,
//! a program that never ends, and one that hears of the reset.

use core::fmt::Write;
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

use lean_boot_uefi::{Address, EVENT_NOTIFY_SIGNAL, Event, Status, groups, tpl};

use crate::guest::{ABORTED, Console, at, call, runtime, write};
use crate::memory::{pool, run};

/// Says how often it was called. With a context it also asks for the reset once more.
unsafe extern "efiapi" fn told(_: Event, again: Address) {
    static TIMES: AtomicU64 = AtomicU64::new(0);
    let times = TIMES.fetch_add(1, Relaxed).wrapping_add(1);
    let _ = writeln!(Console, "told of the reset, call {times}");
    if again != 0 {
        turn_off();
    }
}

fn turn_off() {
    // SAFETY: turns the machine off.
    unsafe { (runtime().reset_system)(2, Status::SUCCESS, 0, 0) };
}

/// Has [`told`] called when the machine is about to be reset.
pub(crate) fn hear_of_reset(level: u64, again: u64) -> Status {
    let mut event = 0;
    call!(create_event_ex(
        EVENT_NOTIFY_SIGNAL,
        level,
        at(told as unsafe extern "efiapi" fn(Event, Address) as *const ()),
        again,
        at(&groups::RESET_SYSTEM),
        at(&raw mut event)
    ))
}

pub(crate) fn cause(part: u64) -> Status {
    static CONSTANT: u64 = 1;
    let mut data = 0_u64;
    match part {
        // Writes to the program's own code and constants.
        10 => write(at(cause as fn(u64) -> Status as *const ()), 0_u64),
        11 => write(at(&raw const CONSTANT), 0_u64),
        // Runs code on the stack, and in memory that was asked for as data.
        12 => data = run(at(&raw mut data)),
        13 => data = run(pool(2, 8).1),
        // Runs code in memory for code that was given back.
        14 => {
            let (_, block) = pool(1, 8);
            data = run(block);
            let _ = call!(free_pool(block));
            data = data.wrapping_add(run(block));
        }
        // Never ends, but for the watchdog, whose one second passes at any level.
        15 => {
            let _ = call!(set_watchdog_timer(1, 0x1_0000, 0, 0));
            loop {
                let _ = call!(stall(1_000_000));
            }
        }
        // Returns after it has ended boot services.
        16 => {
            let _ = crate::leave::leave();
        }
        // The higher one is called first, and again when the lower one asks for a reset too.
        17 => {
            let _ = hear_of_reset(tpl::CALLBACK, 1);
            let _ = hear_of_reset(tpl::NOTIFY, 0);
            turn_off();
        }
        _ => {}
    }
    core::hint::black_box((data, CONSTANT));
    // Nothing has stopped it, so no other part follows.
    ABORTED
}
