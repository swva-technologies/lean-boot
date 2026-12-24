// SPDX-License-Identifier: MIT
//! Time and priority levels: the clock's interrupt, waiting, and the calls to functions of
//! events.
//!
//! There is no regular tick. The clock interrupts when the next timer is due, so a guest that
//! waits sleeps.

use core::fmt::Write;

use lean_boot::events::{Checked, Timer};
use lean_boot_uefi::{Event, Status, groups, tpl};

use crate::calls;
use crate::processor;
use crate::registers::{Console, Interrupts};
use crate::start::{Power, power};
use crate::state::{State, with};

/// How often the function of an event is called while a program waits for it, per second.
/// Such a function may look at something that gives no interrupt.
const POLLS: u64 = 100;
/// Times of timers are in units of 100 ns.
const TIMER_UNITS: u64 = 10_000_000;

/// The clock and its interrupt.
pub(crate) struct Clock {
    /// Ticks per second.
    frequency: u64,
    /// The interrupt controller.
    interrupts: Interrupts,
    /// When the watchdog resets the machine.
    watchdog: Option<u64>,
}

impl Clock {
    /// Starts the interrupts of the clock.
    pub(crate) fn start(interrupts: Interrupts) -> Self {
        processor::wake_at(None);
        interrupts.start();
        Self {
            frequency: processor::frequency().max(1),
            interrupts,
            watchdog: None,
        }
    }

    /// Stops them, for good.
    pub(crate) fn stop(&mut self) {
        processor::wake_at(None);
        self.interrupts.stop();
    }

    /// The ticks in a time, rounded up.
    fn ticks(&self, time: u64, per_second: u64) -> u64 {
        let ticks = u128::from(time).saturating_mul(u128::from(self.frequency));
        u64::try_from(ticks.div_ceil(u128::from(per_second))).unwrap_or(u64::MAX)
    }
}

/// Sets the clock to interrupt when something is due, and by `also` at the latest.
fn arm(s: &State, also: Option<u64>) {
    let times = [s.events.next_due(), s.clock.watchdog, also];
    processor::wake_at(times.into_iter().flatten().min());
}

/// Handles an interrupt. It is called with interrupts masked.
pub(crate) extern "C" fn interrupted() {
    let level = with(|s| {
        if s.clock.interrupts.take() {
            let now = processor::now();
            s.events.expire(now);
            if s.clock.watchdog.is_some_and(|time| time <= now) {
                let _ = writeln!(Console, "the watchdog timer has run out");
                power(Power::Reset);
            }
            arm(s, None);
            s.clock.interrupts.finish();
        }
        s.events.tpl()
    });
    dispatch(level);
}

/// Calls every function that waits and has a level above this one. Interrupts are let through
/// in each, and it may call back into the firmware.
///
/// Every service comes by here when it is done, so this is where a change of the memory map is
/// seen.
fn dispatch(level: u64) {
    with(|s| {
        let key = s.memory.key();
        if core::mem::replace(&mut s.told, key) != key {
            s.events.signal_group(groups::MEMORY_MAP_CHANGE);
        }
    });
    while let Some(notification) = with(|s| s.events.take_next(level)) {
        processor::unmasked(|| calls::notify(&notification));
    }
}

/// Calls the functions that became due by something this call has done.
pub(crate) fn settle() {
    dispatch(with(|s| s.events.tpl()));
}

/// `RaiseTPL`. A level that is lower than the current one changes nothing.
pub(crate) extern "efiapi" fn raise_tpl(new: u64) -> u64 {
    if new >= tpl::HIGH_LEVEL {
        processor::mask();
    }
    with(|s| {
        let old = s.events.tpl();
        s.events.set_tpl(new.clamp(old, tpl::HIGH_LEVEL.max(old)));
        old
    })
}

/// `RestoreTPL`. A level that is higher than the current one changes nothing.
pub(crate) extern "efiapi" fn restore_tpl(old: u64) {
    if old <= with(|s| s.events.tpl()) {
        return_to(old);
    }
}

/// Goes back to a level, whatever the current one is.
pub(crate) fn return_to(level: u64) {
    dispatch(level);
    if level < tpl::HIGH_LEVEL && !with(|s| s.ended) {
        processor::unmask();
    }
}

/// `SetTimer`.
pub(crate) fn set_timer(s: &mut State, event: Event, kind: u32, time: u64) -> Result<(), Status> {
    let ticks = s.clock.ticks(time, TIMER_UNITS);
    let timer = match kind {
        0 => Timer::Cancel,
        // UEFI says that a period of 0 is one tick of the system, which there is none of here.
        1 if time == 0 => Timer::Periodic(s.clock.ticks(1, POLLS)),
        1 => Timer::Periodic(ticks),
        2 => Timer::Relative(ticks),
        _ => return Err(Status::INVALID_PARAMETER),
    };
    s.events.set_timer(event, timer, processor::now())?;
    arm(s, None);
    Ok(())
}

/// `CheckEvent`.
pub(crate) fn check_event(event: Event) -> Status {
    match with(|s| s.events.check(event)) {
        Ok(Checked::Signaled) => Status::SUCCESS,
        Err(status) => status,
        Ok(Checked::Waiting) => {
            settle();
            // The function of the event may just have signaled it.
            if with(|s| s.events.collect(event)) {
                Status::SUCCESS
            } else {
                Status::NOT_READY
            }
        }
    }
}

/// `WaitForEvent`. Answers with the event's place in the list.
pub(crate) fn wait(count: u64, list: u64) -> Result<u64, (Status, u64)> {
    let bad = |status| (status, 0);
    if with(|s| s.events.tpl()) != tpl::APPLICATION {
        return Err(bad(Status::UNSUPPORTED));
    }
    if count == 0 {
        return Err(bad(Status::INVALID_PARAMETER));
    }
    loop {
        let seen = with(|s| s.events.signals());
        let mut polled = false;
        for i in 0..count {
            let at = list.saturating_add(i.saturating_mul(8));
            let event = with(|s| s.reach.load::<u64>(at)).map_err(bad)?;
            match check_event(event) {
                Status::NOT_READY => polled |= with(|s| s.events.polls(event)),
                Status::SUCCESS => return Ok(i),
                status => return Err((status, i)),
            }
        }
        with(|s| {
            // Something was signaled since the events were looked at: look again.
            if s.events.signals() == seen {
                let soon = s.clock.ticks(1, POLLS);
                arm(s, polled.then(|| processor::now().saturating_add(soon)));
                // An interrupt that comes now is taken when the state is given back.
                processor::sleep();
            }
        });
    }
}

/// `Stall`.
pub(crate) extern "efiapi" fn stall(microseconds: u64) -> Status {
    let end = with(|s| {
        let ticks = s.clock.ticks(microseconds, 1_000_000);
        processor::now().saturating_add(ticks)
    });
    while with(|s| {
        if processor::now() >= end {
            arm(s, None);
            return false;
        }
        if s.events.tpl() < tpl::HIGH_LEVEL {
            arm(s, Some(end));
        } else {
            // Nothing else can be handled now, so nothing else should end the sleep.
            processor::wake_at(Some(end));
        }
        processor::sleep();
        true
    }) {}
    Status::SUCCESS
}

/// `SetWatchdogTimer`. 0 seconds turn it off.
pub(crate) fn set_watchdog(s: &mut State, seconds: u64) {
    let ticks = s.clock.ticks(seconds, 1);
    s.clock.watchdog = (seconds != 0).then(|| processor::now().saturating_add(ticks));
    arm(s, None);
}
