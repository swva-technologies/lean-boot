// SPDX-License-Identifier: MIT
//! Events, timers and priority levels.

use core::arch::asm;
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

use lean_boot_uefi::{
    Address, EVENT_EXIT_BOOT_SERVICES, EVENT_NOTIFY_SIGNAL, EVENT_NOTIFY_WAIT, EVENT_TIMER, Event,
    Guid, Status, groups, tpl,
};

use crate::guest::{NOWHERE, at, call, conclude, same};
use crate::memory::{map, pool};

/// Units of 100 ns in a millisecond.
const MILLISECOND: u64 = 10_000;
const CANCEL: u32 = 0;
const PERIODIC: u32 = 1;
const RELATIVE: u32 = 2;

/// What a function of an event has seen.
#[derive(Default)]
struct Seen {
    calls: AtomicU64,
    /// The level it ran at.
    level: AtomicU64,
    /// How many of its own calls went wrong.
    wrong: AtomicU64,
    /// An event to signal.
    other: AtomicU64,
}

/// Ticks of the clock so far, and how many there are in a second.
pub(crate) fn clock() -> (u64, u64) {
    let (now, frequency): (u64, u64);
    // SAFETY: reads two registers.
    unsafe {
        asm!("isb", "mrs {}, cntvct_el0", "mrs {}, cntfrq_el0", out(reg) now, out(reg) frequency)
    };
    (now, frequency)
}

/// The microseconds that something takes.
fn took(work: impl FnOnce()) -> u64 {
    let (start, frequency) = clock();
    work();
    clock().0.wrapping_sub(start).saturating_mul(1_000_000) / frequency.max(1)
}

/// The level that code runs at now.
fn level() -> u64 {
    let old = call!(raise_tpl(tpl::HIGH_LEVEL));
    call!(restore_tpl(old));
    old
}

/// Changes every floating point register, as any function may.
fn spoil() {
    // SAFETY: a call may change all but the lower halves of `v8` to `v15`, which are kept.
    unsafe {
        asm!("movi v0.16b, #0xff", "movi v1.16b, #0xff", "movi v7.16b, #0xff",
            "movi v16.16b, #0xff", "movi v31.16b, #0xff", "msr fpsr, {}", in(reg) 0x1f_u64,
            out("v0") _, out("v1") _, out("v7") _, out("v16") _, out("v31") _);
    }
}

/// The function of an event. It calls back into the firmware.
unsafe extern "efiapi" fn notified(event: Event, context: Address) {
    let seen = core::ptr::with_exposed_provenance::<Seen>(context as usize);
    // SAFETY: the tests give the address of a `Seen` that outlives the event.
    let seen = unsafe { &*seen };
    seen.calls.fetch_add(1, Relaxed);
    let own = level();
    seen.level.store(own, Relaxed);
    let (status, block) = pool(2, 64);
    let mut good = status == Status::SUCCESS && call!(free_pool(block)) == Status::SUCCESS;
    // Nobody can wait above the level of applications.
    let mut index = 0_u64;
    let waited = call!(wait_for_event(1, at(&event), at(&raw mut index)));
    good &= waited == Status::UNSUPPORTED;
    let other = seen.other.load(Relaxed);
    good &= other == 0 || call!(signal_event(other)) == Status::SUCCESS;
    if !good {
        seen.wrong.fetch_add(1, Relaxed);
    }
    spoil();
}

/// The function of an event that is waited for: signals it at the third call.
unsafe extern "efiapi" fn third(event: Event, context: Address) {
    let seen = core::ptr::with_exposed_provenance::<Seen>(context as usize);
    // SAFETY: as in `notified`.
    let seen = unsafe { &*seen };
    if seen.calls.fetch_add(1, Relaxed) == 2 {
        let _ = call!(signal_event(event));
    }
}

/// Only counts. A function that hears of changes of the memory map may not change it.
unsafe extern "efiapi" fn counted(_: Event, context: Address) {
    let seen = core::ptr::with_exposed_provenance::<Seen>(context as usize);
    // SAFETY: as in `notified`.
    unsafe { &*seen }.calls.fetch_add(1, Relaxed);
}

/// The address of `notified`.
fn function() -> Address {
    at(notified as *const ())
}

fn create(kind: u32, level: u64, function: Address, seen: &Seen) -> (Status, Event) {
    let mut event = 0;
    let made = call!(create_event(
        kind,
        level,
        function,
        at(seen),
        at(&raw mut event)
    ));
    (made, event)
}

/// Creates an event, which must work.
fn new(kind: u32, level: u64, seen: &Seen) -> Event {
    let (status, event) = create(kind, level, function(), seen);
    same!(status, Status::SUCCESS);
    event
}

/// Closes an event, once.
fn close(event: Event) {
    same!(call!(close_event(event)), Status::SUCCESS);
    same!(call!(close_event(event)), Status::INVALID_PARAMETER);
}

/// Waits for one of two events.
fn wait(events: [Event; 2]) -> (Status, u64) {
    let mut index = 9;
    let status = call!(wait_for_event(2, at(events.as_ptr()), at(&raw mut index)));
    (status, index)
}

pub(crate) fn test() -> Status {
    arguments();
    signals();
    map_changes();
    for level in [tpl::CALLBACK, tpl::NOTIFY] {
        timers(level);
        levels(level);
    }
    waiting();
    registers();
    let (short, long) = (took(|| stall(2000)), took(|| stall(0)));
    same!((2000..5_000_000).contains(&short), true);
    same!(long < 5_000_000, true);
    conclude("events")
}

fn stall(microseconds: u64) {
    same!(call!(stall(microseconds)), Status::SUCCESS);
}

fn arguments() {
    let (seen, bad) = (Seen::default(), Status::INVALID_PARAMETER);
    let data = 0_u64;
    for (kind, level, function) in [
        (EVENT_NOTIFY_SIGNAL, tpl::CALLBACK, 0),
        (EVENT_NOTIFY_SIGNAL, tpl::CALLBACK, NOWHERE),
        // The stack is no code.
        (EVENT_NOTIFY_WAIT, tpl::CALLBACK, at(&data)),
        (EVENT_NOTIFY_SIGNAL, tpl::APPLICATION, function()),
        (EVENT_NOTIFY_SIGNAL, tpl::HIGH_LEVEL, function()),
        (
            EVENT_NOTIFY_SIGNAL | EVENT_NOTIFY_WAIT,
            tpl::CALLBACK,
            function(),
        ),
        (0x400, tpl::CALLBACK, function()),
    ] {
        same!(create(kind, level, function, &seen), (bad, 0));
    }
    for place in [0, NOWHERE] {
        same!(call!(create_event(0, 0, 0, 0, place)), bad);
    }
    let mut event = 0;
    let place = at(&raw mut event);
    same!(call!(create_event_ex(0, 0, 0, 0, NOWHERE, place)), bad);
    let group = Guid::new(1, 1, 1, [1; 8]);
    let old = call!(create_event_ex(
        EVENT_EXIT_BOOT_SERVICES,
        tpl::CALLBACK,
        function(),
        0,
        at(&group),
        place
    ));
    same!(old, bad);
    for event in [0, 1, u64::MAX] {
        same!(call!(signal_event(event)), bad);
        same!(call!(check_event(event)), bad);
        same!(call!(close_event(event)), bad);
        same!(call!(set_timer(event, RELATIVE, 1)), bad);
    }
    let plain = new(0, 0, &seen);
    same!(call!(set_timer(plain, RELATIVE, 1)), bad);
    let timer = new(EVENT_TIMER, 0, &seen);
    same!(call!(set_timer(timer, 3, 1)), bad);
    same!(call!(set_timer(timer, RELATIVE, u64::MAX)), Status::SUCCESS);
    let mut index = 0_u64;
    let index = at(&raw mut index);
    same!(call!(wait_for_event(0, at(&plain), index)), bad);
    same!(call!(wait_for_event(1, 0, index)), bad);
    same!(call!(wait_for_event(1, NOWHERE, index)), bad);
    same!(call!(wait_for_event(1, at(&plain), NOWHERE)), bad);
    same!(call!(signal_event(plain)), Status::SUCCESS);
    same!(call!(wait_for_event(1, at(&plain), 0)), Status::SUCCESS);
    let with_function = new(EVENT_NOTIFY_SIGNAL, tpl::CALLBACK, &seen);
    same!(call!(check_event(with_function)), bad);
    same!(wait([plain, with_function]), (bad, 1));
    for event in [plain, timer, with_function] {
        close(event);
    }
    // There are many, but not without end.
    let mut events = [0; 200];
    let mut made = 0_usize;
    for place in &mut events {
        let (status, event) = create(0, 0, 0, &seen);
        *place = event;
        if status != Status::SUCCESS {
            same!(status, Status::OUT_OF_RESOURCES);
            break;
        }
        made += 1;
    }
    same!((64..200).contains(&made), true);
    for &event in events.iter().take(made) {
        close(event);
    }
}

fn signals() {
    let (a, b, first) = (Seen::default(), Seen::default(), Seen::default());
    let plain = new(0, 0, &a);
    same!(call!(check_event(plain)), Status::NOT_READY);
    same!(call!(signal_event(plain)), Status::SUCCESS);
    same!(wait([plain, plain]), (Status::SUCCESS, 0));
    same!(call!(check_event(plain)), Status::NOT_READY);
    // A function signals another event at a higher level, which runs inside the first.
    let high = new(EVENT_NOTIFY_SIGNAL, tpl::NOTIFY, &b);
    first.other.store(high, Relaxed);
    let low = new(EVENT_NOTIFY_SIGNAL, tpl::CALLBACK, &first);
    same!(call!(signal_event(low)), Status::SUCCESS);
    for (seen, level) in [(&first, tpl::CALLBACK), (&b, tpl::NOTIFY)] {
        let got = [&seen.calls, &seen.level, &seen.wrong].map(|n| n.load(Relaxed));
        same!(got, [1, level, 0]);
    }
    // Two events of a group.
    let group = Guid::new(7, 7, 7, [7; 8]);
    let mut pair = [0; 2];
    for event in &mut pair {
        let made = call!(create_event_ex(
            EVENT_NOTIFY_SIGNAL,
            tpl::CALLBACK,
            function(),
            at(&a),
            at(&group),
            at(&raw mut *event)
        ));
        same!(made, Status::SUCCESS);
    }
    same!(call!(signal_event(pair[1])), Status::SUCCESS);
    same!(a.calls.load(Relaxed), 2);
    // A timer of the group signals them too.
    let mut timer = 0;
    let made = call!(create_event_ex(
        EVENT_TIMER,
        0,
        0,
        0,
        at(&group),
        at(&raw mut timer)
    ));
    same!(made, Status::SUCCESS);
    same!(call!(set_timer(timer, RELATIVE, 1)), Status::SUCCESS);
    same!(wait([timer, timer]), (Status::SUCCESS, 0));
    same!(a.calls.load(Relaxed), 4);
    close(timer);
    for event in [plain, high, low, pair[0], pair[1]] {
        close(event);
    }
}

/// Who asks for it hears of every change of the memory map.
fn map_changes() {
    let seen = Seen::default();
    let mut event = 0;
    let made = call!(create_event_ex(
        EVENT_NOTIFY_SIGNAL,
        tpl::CALLBACK,
        at(counted as *const ()),
        at(&seen),
        at(&groups::MEMORY_MAP_CHANGE),
        at(&raw mut event)
    ));
    same!(made, Status::SUCCESS);
    let calls = || seen.calls.load(Relaxed);
    same!(calls(), 0);
    // Too large for a region, which would not have to change the map.
    let (status, block) = pool(2, 4097);
    same!((status, calls()), (Status::SUCCESS, 1));
    let key = map(|_| ()).1;
    same!(calls(), 1);
    // What fails changes nothing.
    same!(pool(2, u64::MAX).0.is_error(), true);
    same!((map(|_| ()).1, calls()), (key, 1));
    same!(call!(free_pool(block)), Status::SUCCESS);
    same!(calls(), 2);
    close(event);
}

/// A timer whose function runs at a level.
fn timers(level: u64) {
    let seen = Seen::default();
    let event = new(EVENT_TIMER | EVENT_NOTIFY_SIGNAL, level, &seen);
    let calls = || seen.calls.load(Relaxed);
    same!(
        call!(set_timer(event, RELATIVE, 50 * MILLISECOND)),
        Status::SUCCESS
    );
    same!(calls(), 0);
    let mut spent = 0_u64;
    while calls() == 0 && spent < 1000 {
        let _ = call!(stall(1000));
        spent += 1;
    }
    same!(calls(), 1);
    same!(seen.level.load(Relaxed), level);
    stall(5000);
    same!(calls(), 1);
    same!(
        call!(set_timer(event, PERIODIC, MILLISECOND)),
        Status::SUCCESS
    );
    // It interrupts code that makes no calls.
    let (start, frequency) = clock();
    while calls() < 6 && clock().0.wrapping_sub(start) < 10 * frequency {
        core::hint::spin_loop();
    }
    same!(calls() >= 6, true);
    same!(call!(set_timer(event, CANCEL, 0)), Status::SUCCESS);
    let after = calls();
    stall(5000);
    same!((calls(), seen.wrong.load(Relaxed)), (after, 0));
    close(event);
}

/// What raising the level holds back.
fn levels(level: u64) {
    let seen = Seen::default();
    let event = new(EVENT_TIMER | EVENT_NOTIFY_SIGNAL, level, &seen);
    let calls = || seen.calls.load(Relaxed);
    for raised in [tpl::CALLBACK, tpl::NOTIFY, tpl::HIGH_LEVEL] {
        let before = calls();
        same!(call!(raise_tpl(raised)), tpl::APPLICATION);
        same!(self::level(), raised);
        same!(
            call!(set_timer(event, RELATIVE, MILLISECOND)),
            Status::SUCCESS
        );
        stall(30_000);
        same!(calls() - before, u64::from(raised < level));
        same!(call!(signal_event(event)), Status::SUCCESS);
        call!(restore_tpl(tpl::APPLICATION));
        stall(10_000);
        same!(
            (calls() - before > u64::from(raised < level), self::level()),
            (true, 4)
        );
    }
    // A wrong order changes nothing.
    let old = call!(raise_tpl(tpl::NOTIFY));
    same!(call!(raise_tpl(tpl::CALLBACK)), tpl::NOTIFY);
    call!(restore_tpl(tpl::HIGH_LEVEL));
    same!(self::level(), tpl::NOTIFY);
    call!(restore_tpl(old));
    same!(
        (self::level(), seen.wrong.load(Relaxed)),
        (tpl::APPLICATION, 0)
    );
    close(event);
}

fn waiting() {
    let seen = Seen::default();
    let plain = new(0, 0, &seen);
    let timer = new(EVENT_TIMER, 0, &seen);
    // The time runs before the timer is set, so a pause of the machine cannot make it too short.
    let time = took(|| {
        same!(
            call!(set_timer(timer, RELATIVE, 5 * MILLISECOND)),
            Status::SUCCESS
        );
        same!(wait([plain, timer]), (Status::SUCCESS, 1));
    });
    same!((4000..5_000_000).contains(&time), true);
    let (_, asked) = create(
        EVENT_NOTIFY_WAIT,
        tpl::NOTIFY,
        at(third as *const ()),
        &seen,
    );
    same!(wait([plain, asked]), (Status::SUCCESS, 1));
    same!(seen.calls.load(Relaxed), 3);
    for event in [plain, timer, asked] {
        close(event);
    }
}

/// An interrupt changes no register of what it interrupts, whatever its function does.
fn registers() {
    let seen = Seen::default();
    let event = new(EVENT_TIMER | EVENT_NOTIFY_SIGNAL, tpl::NOTIFY, &seen);
    same!(
        call!(set_timer(event, RELATIVE, 2 * MILLISECOND)),
        Status::SUCCESS
    );
    let (sum, integers, status): (u64, u64, u64);
    // SAFETY: the loop ends when the function has been called, and touches only registers.
    unsafe {
        asm!(
            "msr fpsr, xzr",
            "movi v0.16b, #1", "movi v1.16b, #2", "movi v7.16b, #3",
            "movi v8.16b, #4", "movi v16.16b, #5", "movi v31.16b, #6",
            "mov x0, #1", "mov x1, #2", "mov x17, #3",
            "2: ldr {t}, [{calls}]",
            "cbz {t}, 2b",
            "mrs {status}, fpsr",
            "add v0.16b, v0.16b, v1.16b", "add v0.16b, v0.16b, v7.16b",
            "add v0.16b, v0.16b, v8.16b", "add v0.16b, v0.16b, v16.16b",
            "add v0.16b, v0.16b, v31.16b",
            "umov {sum}, v0.d[1]",
            "add x0, x0, x1", "add {integers}, x0, x17",
            t = out(reg) _, calls = in(reg) at(&seen.calls), sum = out(reg) sum,
            integers = lateout(reg) integers, status = out(reg) status,
            out("x0") _, out("x1") _, out("x17") _,
            out("v0") _, out("v1") _, out("v7") _, out("v8") _, out("v16") _, out("v31") _,
        );
    }
    same!((sum, integers, status), (0x1515_1515_1515_1515, 6, 0));
    close(event);
}
