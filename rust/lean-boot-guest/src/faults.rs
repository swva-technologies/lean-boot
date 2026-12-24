// SPDX-License-Identifier: MIT
//! Parts that must end the machine: accesses that the page permissions of a program forbid,
//! and a program that never ends.

use lean_boot_uefi::Status;

use crate::guest::{ABORTED, at, call, write};
use crate::memory::{pool, run};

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
        _ => {}
    }
    core::hint::black_box((data, CONSTANT));
    // Nothing has stopped it, so no other part follows.
    ABORTED
}
