// SPDX-License-Identifier: MIT
//! Events, their timers, and task priority levels (UEFI 2.11, section 7.1).
//!
//! This decides which function is called next. The calls themselves, the clock and its
//! interrupt are the caller's. Time is in ticks of the clock and never wraps: 64 bits of it
//! last for centuries.

use lean_boot_uefi::{
    EVENT_EXIT_BOOT_SERVICES, EVENT_NOTIFY_SIGNAL, EVENT_NOTIFY_WAIT, EVENT_TIMER,
    EVENT_VIRTUAL_ADDRESS_CHANGE, Guid, Status, groups, tpl,
};

/// How many events there can be at a time.
pub const EVENTS: usize = 128;
/// The low bits of an event's number that say its place. The others are never used twice.
const PLACE_BITS: u32 = 8;
const _: () = assert!(EVENTS <= 1 << PLACE_BITS);

/// When a timer signals its event.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Timer {
    /// Never.
    Cancel,
    /// Each time so many ticks have passed.
    Periodic(u64),
    /// Once, when so many ticks have passed.
    Relative(u64),
}

/// A function to call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Notification {
    /// The event.
    pub event: u64,
    /// The level to call it at.
    pub tpl: u64,
    /// The address of the function.
    pub function: u64,
    /// What to give it.
    pub context: u64,
}

/// What `CheckEvent` found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Checked {
    /// The event was signaled, and is not any more.
    Signaled,
    /// It was not. Its function may be waiting to be called now, and may signal it.
    Waiting,
}

#[derive(Clone, Copy, Debug)]
struct Event {
    number: u64,
    kind: u32,
    tpl: u64,
    function: u64,
    context: u64,
    group: Option<Guid>,
    signaled: bool,
    /// Its turn among the functions that wait to be called.
    turn: Option<u64>,
    /// When its timer signals it.
    due: Option<u64>,
    /// The ticks until the timer does so again, or 0.
    period: u64,
}

impl Event {
    const fn is(&self, flag: u32) -> bool {
        self.kind & flag != 0
    }
}

/// All events, and the level that code runs at.
#[derive(Debug)]
pub struct Events {
    events: [Option<Event>; EVENTS],
    /// Goes up with each event, and is part of its number.
    made: u64,
    /// Goes up with each function that has to wait.
    turns: u64,
    /// Goes up with each signal, so that a waiter sees that there was one.
    signals: u64,
    tpl: u64,
}

impl Default for Events {
    fn default() -> Self {
        Self::new()
    }
}

impl Events {
    /// No events, at the level of applications.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            events: [None; EVENTS],
            made: 0,
            turns: 0,
            signals: 0,
            tpl: tpl::APPLICATION,
        }
    }

    /// The level that code runs at.
    #[must_use]
    pub const fn tpl(&self) -> u64 {
        self.tpl
    }

    /// Sets that level.
    pub const fn set_tpl(&mut self, level: u64) {
        self.tpl = level;
    }

    /// How many signals there were.
    #[must_use]
    pub const fn signals(&self) -> u64 {
        self.signals
    }

    /// `CreateEventEx`. `callable` says whether there is code at an address.
    ///
    /// # Errors
    ///
    /// UEFI's status: the type, the level or the function is wrong, or there are too many.
    pub fn create(
        &mut self,
        kind: u32,
        level: u64,
        function: u64,
        context: u64,
        group: Option<Guid>,
        callable: impl FnOnce(u64) -> bool,
    ) -> Result<u64, Status> {
        // Two old types stand for a group, and cannot be asked for beside one.
        let (kind, group) = match (kind, group) {
            (EVENT_EXIT_BOOT_SERVICES, None) => {
                (EVENT_NOTIFY_SIGNAL, Some(groups::EXIT_BOOT_SERVICES))
            }
            (EVENT_VIRTUAL_ADDRESS_CHANGE, None) => {
                (EVENT_NOTIFY_SIGNAL, Some(groups::VIRTUAL_ADDRESS_CHANGE))
            }
            (kind, group) => (kind, group),
        };
        let notify = kind & !EVENT_TIMER;
        if !matches!(notify, 0 | EVENT_NOTIFY_SIGNAL | EVENT_NOTIFY_WAIT) {
            return Err(Status::INVALID_PARAMETER);
        }
        // Functions run above the level of applications, and never with interrupts masked.
        let level_fits = matches!(level, tpl::CALLBACK | tpl::NOTIFY);
        if notify != 0 && !(level_fits && callable(function)) {
            return Err(Status::INVALID_PARAMETER);
        }
        let place = self.events.iter().position(Option::is_none);
        let place = place.ok_or(Status::OUT_OF_RESOURCES)?;
        self.made = self.made.saturating_add(1);
        let low = u64::try_from(place).map_err(|_| Status::OUT_OF_RESOURCES)?;
        let number = self.made << PLACE_BITS | low;
        if let Some(event) = self.events.get_mut(place) {
            *event = Some(Event {
                number,
                kind,
                tpl: level,
                function,
                context,
                group,
                signaled: false,
                turn: None,
                due: None,
                period: 0,
            });
        }
        Ok(number)
    }

    /// The place of an event, if it is one.
    fn place(&mut self, event: u64) -> Result<&mut Option<Event>, Status> {
        let low = event & (1_u64 << PLACE_BITS).wrapping_sub(1);
        let place = usize::try_from(low)
            .ok()
            .and_then(|i| self.events.get_mut(i));
        place
            .filter(|place| place.is_some_and(|e| e.number == event))
            .ok_or(Status::INVALID_PARAMETER)
    }

    fn get(&mut self, event: u64) -> Result<&mut Event, Status> {
        self.place(event)?.as_mut().ok_or(Status::INVALID_PARAMETER)
    }

    /// Whether this is an event.
    #[must_use]
    pub fn exists(&mut self, event: u64) -> bool {
        self.get(event).is_ok()
    }

    /// `CloseEvent`. Its function is not called any more, even if it was about to be.
    ///
    /// # Errors
    ///
    /// UEFI's status: there is no such event.
    pub fn close(&mut self, event: u64) -> Result<(), Status> {
        *self.place(event)? = None;
        Ok(())
    }

    /// Closes the events whose functions lie in memory that is taken back.
    pub fn close_within(&mut self, start: u64, end: u64) {
        for place in &mut self.events {
            if place.is_some_and(|e| {
                e.kind & !EVENT_TIMER != 0 && start <= e.function && e.function < end
            }) {
                *place = None;
            }
        }
    }

    /// `SignalEvent`. If the event is in a group, all of the group is signaled.
    ///
    /// # Errors
    ///
    /// UEFI's status: there is no such event.
    pub fn signal(&mut self, event: u64) -> Result<(), Status> {
        let found = *self.get(event)?;
        match found.group {
            Some(group) if !found.signaled => self.signal_group(group),
            Some(_) => {}
            None => self.raise(|e| e.number == event),
        }
        Ok(())
    }

    /// Signals every event of a group.
    pub fn signal_group(&mut self, group: Guid) {
        self.raise(|e| e.group == Some(group));
    }

    /// Signals the events that a test picks, if they are not signaled already.
    fn raise(&mut self, picked: impl Fn(&Event) -> bool) {
        for event in self.events.iter_mut().flatten() {
            if event.signaled || !picked(event) {
                continue;
            }
            event.signaled = true;
            self.signals = self.signals.wrapping_add(1);
            if event.is(EVENT_NOTIFY_SIGNAL) {
                event.turn = Some(self.turns);
                self.turns = self.turns.saturating_add(1);
            }
        }
    }

    /// `CheckEvent`.
    ///
    /// # Errors
    ///
    /// UEFI's status: there is no such event, or nobody can wait for it because its function
    /// is called when it is signaled.
    pub fn check(&mut self, event: u64) -> Result<Checked, Status> {
        let turn = self.turns;
        let found = self.get(event)?;
        if found.is(EVENT_NOTIFY_SIGNAL) {
            return Err(Status::INVALID_PARAMETER);
        }
        if found.signaled {
            found.signaled = false;
            return Ok(Checked::Signaled);
        }
        if found.is(EVENT_NOTIFY_WAIT) && found.turn.is_none() {
            found.turn = Some(turn);
            self.turns = turn.saturating_add(1);
        }
        Ok(Checked::Waiting)
    }

    /// Whether an event is signaled. It is not after.
    pub fn collect(&mut self, event: u64) -> bool {
        self.get(event)
            .is_ok_and(|e| core::mem::take(&mut e.signaled))
    }

    /// Whether an event is signaled only by a function that has to be called again and again.
    #[must_use]
    pub fn polls(&mut self, event: u64) -> bool {
        self.get(event).is_ok_and(|e| e.is(EVENT_NOTIFY_WAIT))
    }

    /// `SetTimer`, at time `now`.
    ///
    /// # Errors
    ///
    /// UEFI's status: there is no such event, or it has no timer.
    pub fn set_timer(&mut self, event: u64, timer: Timer, now: u64) -> Result<(), Status> {
        let found = self.get(event)?;
        if !found.is(EVENT_TIMER) {
            return Err(Status::INVALID_PARAMETER);
        }
        (found.due, found.period) = match timer {
            Timer::Cancel => (None, 0),
            Timer::Relative(ticks) => (Some(now.saturating_add(ticks)), 0),
            // A period of nothing would never let anything else run.
            Timer::Periodic(ticks) => (Some(now.saturating_add(ticks)), ticks.max(1)),
        };
        Ok(())
    }

    /// Signals the events whose timers are due, each with its group. A timer that was due
    /// more than once since the last look signals once.
    pub fn expire(&mut self, now: u64) {
        for place in 0..EVENTS {
            let Some(event) = self.events.get_mut(place).and_then(Option::as_mut) else {
                continue;
            };
            let Some(due) = event.due.filter(|&due| due <= now) else {
                continue;
            };
            event.due = now
                .saturating_sub(due)
                .checked_div(event.period)
                .map(|missed| {
                    let ticks = missed.saturating_add(1).saturating_mul(event.period);
                    due.saturating_add(ticks)
                });
            let number = event.number;
            // It is an event, since it was just found.
            let _ = self.signal(number);
        }
    }

    /// When the next timer is due.
    #[must_use]
    pub fn next_due(&self) -> Option<u64> {
        self.events.iter().flatten().filter_map(|e| e.due).min()
    }

    /// Stops every timer.
    pub fn stop_timers(&mut self) {
        for event in self.events.iter_mut().flatten() {
            event.due = None;
        }
    }

    /// Takes the next function to call: the one of the highest level above `level`, and of
    /// those the first that was to be called. Code then runs at its level. If there is none,
    /// code runs at `level`.
    pub fn take_next(&mut self, level: u64) -> Option<Notification> {
        let waiting = self.events.iter_mut().flatten();
        let next = waiting
            .filter(|e| e.tpl > level)
            .filter_map(|e| e.turn.map(|turn| (core::cmp::Reverse(e.tpl), turn, e)))
            .min_by_key(|&(level, turn, _)| (level, turn));
        let Some((_, _, event)) = next else {
            self.tpl = level;
            return None;
        };
        event.turn = None;
        if event.is(EVENT_NOTIFY_SIGNAL) {
            event.signaled = false;
        }
        self.tpl = event.tpl;
        Some(Notification {
            event: event.number,
            tpl: event.tpl,
            function: event.function,
            context: event.context,
        })
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    const CODE: u64 = 0x1000;

    fn make(events: &mut Events, kind: u32, level: u64) -> u64 {
        events
            .create(kind, level, CODE, kind.into(), None, |f| f == CODE)
            .unwrap()
    }

    fn next(events: &mut Events, level: u64) -> Option<u64> {
        events.take_next(level).map(|n| n.event)
    }

    #[test]
    fn functions_run_by_level_and_then_in_order() {
        let mut e = Events::new();
        let low = make(&mut e, EVENT_NOTIFY_SIGNAL, tpl::CALLBACK);
        let first = make(&mut e, EVENT_NOTIFY_SIGNAL, tpl::NOTIFY);
        let second = make(&mut e, EVENT_NOTIFY_SIGNAL, tpl::NOTIFY);
        for event in [low, second, first, second] {
            e.signal(event).unwrap();
        }
        assert_eq!(next(&mut e, tpl::NOTIFY), None);
        assert_eq!(next(&mut e, tpl::APPLICATION), Some(second));
        assert_eq!(e.tpl(), tpl::NOTIFY);
        assert_eq!(next(&mut e, tpl::CALLBACK), Some(first));
        assert_eq!(next(&mut e, tpl::CALLBACK), None);
        assert_eq!(next(&mut e, tpl::APPLICATION), Some(low));
        assert_eq!(next(&mut e, tpl::APPLICATION), None);
        assert_eq!(e.tpl(), tpl::APPLICATION);
    }

    #[test]
    fn timers_repeat_and_skip_what_was_missed() {
        let mut e = Events::new();
        let event = make(&mut e, EVENT_TIMER, 0);
        e.set_timer(event, Timer::Periodic(10), 100).unwrap();
        assert_eq!(e.next_due(), Some(110));
        e.expire(109);
        assert_eq!(e.check(event), Ok(Checked::Waiting));
        e.expire(135);
        assert_eq!(e.next_due(), Some(140));
        assert_eq!(e.check(event), Ok(Checked::Signaled));
        assert_eq!(e.check(event), Ok(Checked::Waiting));
        e.set_timer(event, Timer::Relative(5), 200).unwrap();
        e.expire(205);
        assert_eq!(e.next_due(), None);
        assert_eq!(e.check(event), Ok(Checked::Signaled));
        e.set_timer(event, Timer::Relative(5), 300).unwrap();
        e.set_timer(event, Timer::Cancel, 300).unwrap();
        assert_eq!(e.next_due(), None);
    }

    #[test]
    fn a_closed_event_is_gone_for_good() {
        let mut e = Events::new();
        let event = make(&mut e, EVENT_NOTIFY_SIGNAL, tpl::CALLBACK);
        e.signal(event).unwrap();
        e.close(event).unwrap();
        assert_eq!(next(&mut e, tpl::APPLICATION), None);
        let another = make(&mut e, 0, 0);
        assert_ne!(event, another);
        assert_eq!(event & 0xff, another & 0xff);
        for call in [Events::close, Events::signal] {
            assert_eq!(call(&mut e, event), Err(Status::INVALID_PARAMETER));
        }
        assert_eq!(e.check(event), Err(Status::INVALID_PARAMETER));
    }

    #[test]
    fn a_group_is_signaled_as_one() {
        let mut e = Events::new();
        let group = Some(groups::MEMORY_MAP_CHANGE);
        let kind = EVENT_NOTIFY_SIGNAL;
        let a = e.create(kind, tpl::CALLBACK, CODE, 0, group, |_| true);
        let b = e.create(0, 0, 0, 0, group, |_| true);
        let other = make(&mut e, 0, 0);
        e.signal(b.unwrap()).unwrap();
        assert_eq!(next(&mut e, tpl::APPLICATION), Some(a.unwrap()));
        assert_eq!(e.check(b.unwrap()), Ok(Checked::Signaled));
        assert_eq!(e.check(other), Ok(Checked::Waiting));
    }

    #[test]
    fn a_timer_signals_its_group() {
        let mut e = Events::new();
        let group = Some(groups::MEMORY_MAP_CHANGE);
        let timer = e.create(EVENT_TIMER, 0, 0, 0, group, |_| true).unwrap();
        let peer = e.create(EVENT_NOTIFY_SIGNAL, tpl::CALLBACK, CODE, 0, group, |_| true);
        let other = make(&mut e, 0, 0);
        e.set_timer(timer, Timer::Periodic(10), 0).unwrap();
        e.expire(9);
        assert_eq!(next(&mut e, tpl::APPLICATION), None);
        e.expire(10);
        assert_eq!(next(&mut e, tpl::APPLICATION), Some(peer.unwrap()));
        assert_eq!(e.next_due(), Some(20));
        assert_eq!(e.check(timer), Ok(Checked::Signaled));
        assert_eq!(e.check(other), Ok(Checked::Waiting));
    }

    #[test]
    fn waiting_calls_the_function_of_the_event() {
        let mut e = Events::new();
        let event = make(&mut e, EVENT_NOTIFY_WAIT, tpl::NOTIFY);
        assert_eq!(e.check(event), Ok(Checked::Waiting));
        assert_eq!(e.check(event), Ok(Checked::Waiting));
        assert_eq!(next(&mut e, tpl::APPLICATION), Some(event));
        assert_eq!(next(&mut e, tpl::APPLICATION), None);
        e.signal(event).unwrap();
        assert_eq!(e.check(event), Ok(Checked::Signaled));
    }

    #[test]
    fn what_makes_no_sense_is_refused() {
        let mut e = Events::new();
        let mut refused = |kind, level, function, group| {
            let answer = e.create(kind, level, function, 0, group, |f| f == CODE);
            assert_eq!(answer, Err(Status::INVALID_PARAMETER));
        };
        for kind in [1, 0x300, EVENT_NOTIFY_SIGNAL | 0x4000_0000, u32::MAX] {
            refused(kind, tpl::CALLBACK, CODE, None);
        }
        for level in [0, tpl::APPLICATION, 9, tpl::HIGH_LEVEL, u64::MAX] {
            refused(EVENT_NOTIFY_SIGNAL, level, CODE, None);
        }
        refused(EVENT_NOTIFY_WAIT, tpl::CALLBACK, 0, None);
        let group = Some(groups::MEMORY_MAP_CHANGE);
        refused(EVENT_EXIT_BOOT_SERVICES, tpl::CALLBACK, CODE, group);
        let plain = make(&mut e, 0, 0);
        assert!(e.set_timer(plain, Timer::Relative(1), 0).is_err());
        let signal = make(&mut e, EVENT_NOTIFY_SIGNAL, tpl::CALLBACK);
        assert_eq!(e.check(signal), Err(Status::INVALID_PARAMETER));
        for _ in 2..EVENTS {
            make(&mut e, 0, 0);
        }
        let full = e.create(0, 0, 0, 0, None, |_| true);
        assert_eq!(full, Err(Status::OUT_OF_RESOURCES));
    }

    #[test]
    fn events_of_code_that_goes_are_closed() {
        let mut e = Events::new();
        let inside = make(&mut e, EVENT_NOTIFY_SIGNAL, tpl::CALLBACK);
        let without = make(&mut e, 0, 0);
        e.close_within(CODE, CODE.saturating_add(1));
        assert!(e.signal(inside).is_err() && e.signal(without).is_ok());
    }
}
