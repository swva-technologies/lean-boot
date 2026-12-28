// SPDX-License-Identifier: MIT
//! Time and priority levels: interrupts, waiting, and the calls to functions of events.
//!
//! There is no regular tick. The clock interrupts when the next timer is due, so a guest that
//! waits sleeps.

use core::fmt::Write;

use lean_boot::events::{Checked, Events, Timer};
use lean_boot_uefi::{Event, Status, groups, tpl};

use crate::calls;
use crate::devices::Devices;
use crate::processor;
use crate::registers::{Console, Interrupts, Taken};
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

    /// The interrupt controller.
    pub(crate) const fn interrupts(&mut self) -> &mut Interrupts {
        &mut self.interrupts
    }

    /// The time that comes so many milliseconds from now.
    pub(crate) fn after(&self, milliseconds: u64) -> u64 {
        processor::now().saturating_add(self.ticks(milliseconds, 1000))
    }

    /// The ticks in a time, rounded up.
    fn ticks(&self, time: u64, per_second: u64) -> u64 {
        let ticks = u128::from(time).saturating_mul(u128::from(self.frequency));
        u64::try_from(ticks.div_ceil(u128::from(per_second))).unwrap_or(u64::MAX)
    }
}

/// Sets the clock to interrupt when something is due, and by `also` at the latest.
fn arm(events: &Events, clock: &Clock, devices: &Devices, also: Option<u64>) {
    let times = [
        events.next_due(),
        clock.watchdog,
        devices.terminal.due(),
        also,
    ];
    processor::wake_at(times.into_iter().flatten().min());
}

/// Sets the clock again after something has changed.
fn rearm(s: &State) {
    arm(&s.events, &s.clock, &s.devices, None);
}

/// Handles one interrupt, if there is one.
fn service(events: &mut Events, clock: &mut Clock, devices: &mut Devices) {
    match clock.interrupts.take() {
        Taken::Nothing => return,
        Taken::Timer => {
            let now = processor::now();
            events.expire(now);
            devices.terminal.expire(now, events);
            if clock.watchdog.is_some_and(|time| time <= now) {
                let _ = writeln!(Console, "the watchdog timer has run out");
                power(Power::Reset);
            }
        }
        Taken::Device(number) => {
            if !devices.interrupted(number, events) {
                clock.interrupts.disable(number);
            }
        }
    }
    arm(events, clock, devices, None);
    clock.interrupts.finish();
}

/// Sleeps until an interrupt comes, and handles it. This is how the firmware waits for a device,
/// with interrupts masked: functions of events run when the service is done. `false` if it is
/// `end` already.
pub(crate) fn nap(events: &mut Events, clock: &mut Clock, devices: &mut Devices, end: u64) -> bool {
    if processor::now() >= end {
        return false;
    }
    arm(events, clock, devices, Some(end));
    processor::sleep();
    service(events, clock, devices);
    true
}

/// The same for a device that gives no interrupt: it sleeps for a tenth of a millisecond at most, and
/// then somebody looks at the device again.
pub(crate) fn doze(
    events: &mut Events,
    clock: &mut Clock,
    devices: &mut Devices,
    end: u64,
) -> bool {
    let now = processor::now();
    let soon = now.saturating_add(clock.ticks(1, 10_000));
    now < end && (nap(events, clock, devices, soon.min(end)) || processor::now() < end)
}

/// Handles an interrupt. It is called with interrupts masked.
pub(crate) extern "C" fn interrupted() {
    let level = with(|s| {
        service(&mut s.events, &mut s.clock, &mut s.devices);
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
    #[cfg(feature = "counted")]
    let _ = processor::executed();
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
    rearm(s);
    Ok(())
}

/// `CheckEvent`.
pub(crate) fn check_event(event: Event) -> Status {
    let checked = with(|s| {
        if s.events.exists(event) && s.devices.terminal.is_for_keys(event) {
            // It stays ready for as long as there are keys to read.
            s.devices.listen(&mut s.events);
            s.events.collect(event);
            return if s.devices.terminal.has_keys() {
                Ok(Checked::Signaled)
            } else {
                Err(Status::NOT_READY)
            };
        }
        s.events.check(event)
    });
    match checked {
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
                let soon = polled.then(|| processor::now().saturating_add(soon));
                arm(&s.events, &s.clock, &s.devices, soon);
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
            rearm(s);
            return false;
        }
        if s.events.tpl() < tpl::HIGH_LEVEL {
            arm(&s.events, &s.clock, &s.devices, Some(end));
            processor::sleep();
            true
        } else {
            // Nobody else takes the interrupts now, and one that stays would end every sleep.
            nap(&mut s.events, &mut s.clock, &mut s.devices, end)
        }
    }) {}
    Status::SUCCESS
}

/// `SetWatchdogTimer`. 0 seconds turn it off.
pub(crate) fn set_watchdog(s: &mut State, seconds: u64) {
    let ticks = s.clock.ticks(seconds, 1);
    s.clock.watchdog = (seconds != 0).then(|| processor::now().saturating_add(ticks));
    rearm(s);
}
