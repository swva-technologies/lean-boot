// SPDX-License-Identifier: MIT
//! Who uses which protocol, and who asked to hear of new ones (UEFI 2.11, section 7.3).
//!
//! The proved table in `lean-boot-handles` says which protocols there are. This remembers the
//! rest: the uses that `OpenProtocol` records, and what `RegisterProtocolNotify` promises.

use lean_boot_handles::{ENTRIES, Protocol};
use lean_boot_uefi::Status;
use lean_boot_uefi::tables::OpenProtocolInformation;

/// How many uses can be recorded at a time.
pub const USES: usize = 256;
/// How many programs' events can wait for new protocols.
pub const WATCHES: usize = 32;
/// How many new protocols can wait until somebody asks for them.
pub const NEWS: usize = 256;

/// `EFI_OPEN_PROTOCOL_BY_HANDLE_PROTOCOL`.
pub const BY_HANDLE: u32 = 1;
/// `EFI_OPEN_PROTOCOL_GET_PROTOCOL`.
pub const GET: u32 = 2;
/// `EFI_OPEN_PROTOCOL_TEST_PROTOCOL`.
pub const TEST: u32 = 4;
/// `EFI_OPEN_PROTOCOL_BY_CHILD_CONTROLLER`.
pub const BY_CHILD: u32 = 8;
/// `EFI_OPEN_PROTOCOL_BY_DRIVER`.
pub const BY_DRIVER: u32 = 0x10;
/// `EFI_OPEN_PROTOCOL_EXCLUSIVE`.
pub const EXCLUSIVE: u32 = 0x20;
/// The uses that are in nobody's way.
pub const LIGHT: u32 = BY_HANDLE | GET | TEST;

/// A protocol on a handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Target {
    /// The handle.
    pub handle: u64,
    /// The protocol.
    pub protocol: Protocol,
}

/// A use of a protocol: of what, by whom, and how often it was opened that way.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Use {
    /// What is used.
    pub target: Target,
    /// The program or driver that uses it.
    pub agent: u64,
    /// The controller it is used for, or 0.
    pub controller: u64,
    /// How it was opened.
    pub attributes: u32,
    /// How many times.
    pub count: u32,
}

/// Why a protocol cannot be opened as asked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Conflict {
    /// The same driver has it for the same controller.
    AlreadyStarted,
    /// Somebody has it for themselves.
    Denied,
    /// A driver has it for a controller, and may give it back if it is asked to.
    Driver(u64, u64),
}

/// All uses.
#[derive(Debug)]
pub struct Uses([Option<Use>; USES]);

impl Default for Uses {
    fn default() -> Self {
        Self::new()
    }
}

impl Uses {
    /// None.
    #[must_use]
    pub const fn new() -> Self {
        Self([None; USES])
    }

    /// The uses there are.
    pub fn iter(&self) -> impl Iterator<Item = &Use> {
        self.0.iter().flatten()
    }

    /// The uses of a protocol.
    pub fn of(&self, target: Target) -> impl Iterator<Item = &Use> {
        self.iter().filter(move |u| u.target == target)
    }

    /// What `OpenProtocol` asks of the handles that come with the attributes.
    ///
    /// # Errors
    ///
    /// UEFI's status: the attributes are none there are, or a handle they need is wrong.
    pub fn check(
        target: Target,
        agent: u64,
        controller: u64,
        attributes: u32,
        is_open: impl Fn(u64) -> bool,
    ) -> Result<(), Status> {
        let right = match attributes {
            BY_HANDLE | GET | TEST => true,
            BY_CHILD => is_open(agent) && is_open(controller) && controller != target.handle,
            EXCLUSIVE => is_open(agent),
            _ if attributes & !EXCLUSIVE == BY_DRIVER => is_open(agent) && is_open(controller),
            _ => false,
        };
        if right {
            Ok(())
        } else {
            Err(Status::INVALID_PARAMETER)
        }
    }

    /// Whether other uses are in the way of a new one.
    ///
    /// # Errors
    ///
    /// The conflict.
    pub fn conflict(&self, target: Target, agent: u64, attributes: u32) -> Result<(), Conflict> {
        if attributes & (BY_DRIVER | EXCLUSIVE) == 0 {
            return Ok(());
        }
        let mut driver = None;
        for u in self.of(target) {
            // UEFI asks only who the driver is, not what it has the protocol for.
            if u.attributes & BY_DRIVER != 0 && u.attributes == attributes && u.agent == agent {
                return Err(Conflict::AlreadyStarted);
            }
            if u.attributes & EXCLUSIVE != 0 {
                return Err(Conflict::Denied);
            }
            if u.attributes & BY_DRIVER != 0 {
                driver = Some((u.agent, u.controller));
            }
        }
        match driver {
            None => Ok(()),
            Some((agent, controller)) if attributes & EXCLUSIVE != 0 => {
                Err(Conflict::Driver(agent, controller))
            }
            Some(_) => Err(Conflict::Denied),
        }
    }

    /// Records a use. `TEST` leaves no trace. A use that is in nobody's way is recorded only as
    /// long as there is room, and goes when one that matters needs its place.
    ///
    /// # Errors
    ///
    /// UEFI's status: there is no room for it.
    pub fn add(
        &mut self,
        target: Target,
        agent: u64,
        controller: u64,
        attributes: u32,
    ) -> Result<(), Status> {
        if attributes == TEST {
            return Ok(());
        }
        let mut uses = self.0.iter_mut().flatten();
        if let Some(u) = uses.find(|u| {
            (u.target, u.agent, u.controller, u.attributes)
                == (target, agent, controller, attributes)
        }) {
            u.count = u.count.saturating_add(1);
            return Ok(());
        }
        let is_light = |attributes: u32| attributes & LIGHT != 0;
        let free = self.0.iter().position(Option::is_none);
        let place = free.or_else(|| {
            let mut uses = self.0.iter();
            uses.position(|u| u.is_some_and(|u| is_light(u.attributes)))
                .filter(|_| !is_light(attributes))
        });
        let Some(place) = place.and_then(|i| self.0.get_mut(i)) else {
            return if is_light(attributes) {
                Ok(())
            } else {
                Err(Status::OUT_OF_RESOURCES)
            };
        };
        *place = Some(Use {
            target,
            agent,
            controller,
            attributes,
            count: 1,
        });
        Ok(())
    }

    /// Forgets the uses that a test picks, and says whether there were any.
    pub fn forget(&mut self, picked: impl Fn(&Use) -> bool) -> bool {
        let mut any = false;
        for place in &mut self.0 {
            if place.as_ref().is_some_and(&picked) {
                *place = None;
                any = true;
            }
        }
        any
    }
}

impl From<&Use> for OpenProtocolInformation {
    fn from(u: &Use) -> Self {
        Self {
            agent: u.agent,
            controller: u.controller,
            attributes: u.attributes,
            count: u.count,
        }
    }
}

/// An event that waits for a protocol, and what is new since it was last asked for.
#[derive(Debug)]
pub struct Watches {
    watches: [Option<(Protocol, u64)>; WATCHES],
    /// The watch's key and the handle, the oldest first.
    news: [Option<(u64, u64)>; NEWS],
}

impl Default for Watches {
    fn default() -> Self {
        Self::new()
    }
}

impl Watches {
    /// None.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            watches: [None; WATCHES],
            news: [None; NEWS],
        }
    }

    /// Every watch with its key, which is not 0.
    fn keyed(&self) -> impl Iterator<Item = (u64, Protocol, u64)> {
        let watches = (1..).zip(&self.watches);
        watches.filter_map(|(key, w)| w.map(|(protocol, event)| (key, protocol, event)))
    }

    /// Starts a watch, and answers with its key. The handles that have the protocol already
    /// are its first news.
    ///
    /// # Errors
    ///
    /// UEFI's status: there is no room for it or for its news.
    pub fn add(
        &mut self,
        protocol: Protocol,
        event: u64,
        handles: impl Iterator<Item = u64>,
    ) -> Result<u64, Status> {
        let mut places = (1..).zip(&mut self.watches);
        let (key, place) = places
            .find(|(_, place)| place.is_none())
            .ok_or(Status::OUT_OF_RESOURCES)?;
        let mut news = self.news;
        let mut free = news.iter_mut().filter(|place| place.is_none());
        for handle in handles {
            *free.next().ok_or(Status::OUT_OF_RESOURCES)? = Some((key, handle));
        }
        self.news = news;
        *place = Some((protocol, event));
        Ok(key)
    }

    /// Ends the watches whose events are closed.
    pub fn end(&mut self, mut is_closed: impl FnMut(u64) -> bool) {
        for (key, place) in (1..).zip(&mut self.watches) {
            if place.is_some_and(|(_, event)| is_closed(event)) {
                *place = None;
                Self::remove(&mut self.news, |&(k, _)| k == key);
            }
        }
    }

    /// Takes the news out that a test picks. The others stay in order.
    fn remove(news: &mut [Option<(u64, u64)>; NEWS], picked: impl Fn(&(u64, u64)) -> bool) {
        let mut kept = [None; NEWS];
        let rest = news.iter().flatten().filter(|n| !picked(n));
        for (to, from) in kept.iter_mut().zip(rest) {
            *to = Some(*from);
        }
        *news = kept;
    }

    /// Notes that a protocol was put on a handle. Gives the events to signal.
    ///
    /// # Errors
    ///
    /// UEFI's status: nobody asks for the news, and there is no room for more.
    pub fn note(&mut self, target: Target) -> Result<impl Iterator<Item = u64> + use<>, Status> {
        let mut news = self.news;
        let mut events = [None; WATCHES];
        for ((key, protocol, event), to) in self.keyed().zip(&mut events) {
            if protocol != target.protocol {
                continue;
            }
            *to = Some(event);
            if !news.contains(&Some((key, target.handle))) {
                let place = news.iter_mut().find(|place| place.is_none());
                *place.ok_or(Status::OUT_OF_RESOURCES)? = Some((key, target.handle));
            }
        }
        self.news = news;
        Ok(events.into_iter().flatten())
    }

    /// Notes that a protocol was taken from a handle, so it is no news any more.
    pub fn gone(&mut self, target: Target) {
        let mut news = self.news;
        for (key, protocol, _) in self.keyed() {
            if protocol == target.protocol {
                Self::remove(&mut news, |n| *n == (key, target.handle));
            }
        }
        self.news = news;
    }

    /// The next handle that is new to a watch. It stays new until it is taken.
    ///
    /// # Errors
    ///
    /// UEFI's status: there is no such watch, or nothing new.
    pub fn next(&self, key: u64) -> Result<u64, Status> {
        let first = self.news.iter().flatten().find(|n| n.0 == key);
        first.map(|n| n.1).ok_or(Status::NOT_FOUND)
    }

    /// Takes that handle, so that the one after it is next.
    pub fn take_next(&mut self, key: u64) {
        if let Ok(handle) = self.next(key) {
            Self::remove(&mut self.news, |n| *n == (key, handle));
        }
    }
}

/// Which open handles changed last, so that `StartImage` finds those a program has changed.
#[derive(Debug)]
pub struct Changes {
    /// Goes up with each change.
    count: u64,
    /// Handles, and the count at the last change of each. Each open handle has a protocol, so
    /// there are never more than the table of protocols has entries.
    last: [Option<(u64, u64)>; ENTRIES],
}

impl Default for Changes {
    fn default() -> Self {
        Self::new()
    }
}

impl Changes {
    /// None.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            count: 0,
            last: [None; ENTRIES],
        }
    }

    /// How many changes there were.
    #[must_use]
    pub const fn count(&self) -> u64 {
        self.count
    }

    /// Notes that a handle was made, or that its protocols changed.
    pub fn note(&mut self, handle: u64) {
        self.forget(handle);
        self.count = self.count.saturating_add(1);
        if let Some(place) = self.last.iter_mut().find(|place| place.is_none()) {
            *place = Some((handle, self.count));
        }
    }

    /// Forgets a handle, which is closed.
    pub fn forget(&mut self, handle: u64) {
        for place in &mut self.last {
            if place.is_some_and(|(h, _)| h == handle) {
                *place = None;
            }
        }
    }

    /// The handles that changed after there were `count` changes, in no order.
    pub fn since(&self, count: u64) -> impl Iterator<Item = u64> {
        let changed = self.last.iter().flatten();
        changed.filter(move |(_, c)| *c > count).map(|(h, _)| *h)
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    extern crate std;
    use super::*;
    use std::vec::Vec;

    const TARGET: Target = Target {
        handle: 1,
        protocol: Protocol(1, 1),
    };

    #[test]
    fn one_driver_at_a_time() {
        let mut uses = Uses::new();
        uses.add(TARGET, 10, 0, GET).unwrap();
        uses.add(TARGET, 10, 1, BY_DRIVER).unwrap();
        let asks = |uses: &Uses, agent, attributes| uses.conflict(TARGET, agent, attributes);
        assert_eq!(asks(&uses, 10, BY_DRIVER), Err(Conflict::AlreadyStarted));
        assert_eq!(asks(&uses, 11, BY_DRIVER), Err(Conflict::Denied));
        assert_eq!(asks(&uses, 11, EXCLUSIVE), Err(Conflict::Driver(10, 1)));
        assert_eq!(asks(&uses, 11, GET), Ok(()));
        let other = Target {
            handle: 2,
            ..TARGET
        };
        assert_eq!(uses.conflict(other, 11, BY_DRIVER), Ok(()));
        assert!(uses.forget(|u| u.agent == 10) && !uses.forget(|u| u.agent == 10));
        uses.add(TARGET, 12, 0, EXCLUSIVE).unwrap();
        for attributes in [BY_DRIVER, EXCLUSIVE, BY_DRIVER | EXCLUSIVE] {
            assert_eq!(asks(&uses, 11, attributes), Err(Conflict::Denied));
        }
    }

    #[test]
    fn attributes_need_their_handles() {
        let check = |agent, controller, attributes| {
            Uses::check(TARGET, agent, controller, attributes, |h| h <= 3).is_ok()
        };
        assert!(check(9, 9, BY_HANDLE) && check(9, 9, GET) && check(9, 9, TEST));
        assert!(check(2, 3, BY_CHILD) && !check(2, 1, BY_CHILD) && !check(9, 3, BY_CHILD));
        assert!(check(2, 1, BY_DRIVER) && !check(2, 9, BY_DRIVER) && !check(9, 2, EXCLUSIVE));
        assert!(check(2, 1, BY_DRIVER | EXCLUSIVE) && check(2, 9, EXCLUSIVE));
        for attributes in [0, 3, BY_CHILD | EXCLUSIVE, 0x40, BY_DRIVER | 0x40, u32::MAX] {
            assert!(!check(1, 1, attributes));
        }
    }

    #[test]
    fn the_same_use_is_counted() {
        let mut uses = Uses::new();
        for _ in 0..3 {
            uses.add(TARGET, 5, 0, GET).unwrap();
            uses.add(TARGET, 5, 0, TEST).unwrap();
        }
        let counts: Vec<_> = uses.of(TARGET).map(|u| (u.attributes, u.count)).collect();
        assert_eq!(counts, [(GET, 3)]);
        // Those that matter get the places of those that do not.
        for agent in (0..).take(USES) {
            uses.add(TARGET, agent, 7, GET).unwrap();
        }
        assert_eq!(uses.iter().count(), USES);
        for agent in (0..).take(USES) {
            uses.add(TARGET, agent, 9, BY_CHILD).unwrap();
        }
        assert_eq!(uses.add(TARGET, 0, 8, GET), Ok(()));
        assert!(uses.iter().all(|u| u.attributes == BY_CHILD));
        let full = Err(Status::OUT_OF_RESOURCES);
        assert_eq!(uses.add(TARGET, 0, 8, BY_CHILD), full);
    }

    #[test]
    fn a_watch_hears_of_each_handle_once() {
        let mut w = Watches::new();
        let key = w.add(TARGET.protocol, 100, [9, 8].into_iter()).unwrap();
        let other = w.add(Protocol(2, 2), 200, [].into_iter()).unwrap();
        for handle in [3, 1, 3, 4] {
            let events: Vec<_> = w.note(Target { handle, ..TARGET }).unwrap().collect();
            assert_eq!(events, [100]);
        }
        w.gone(TARGET);
        for handle in [9, 8, 3, 4] {
            assert_eq!((w.next(key), w.next(key)), (Ok(handle), Ok(handle)));
            w.take_next(key);
        }
        for key in [key, other, 0, 99] {
            w.take_next(key);
            assert_eq!(w.next(key), Err(Status::NOT_FOUND));
        }
        w.end(|event| event == 100);
        assert_eq!(w.note(TARGET).unwrap().count(), 0);
    }

    #[test]
    fn a_refused_note_changes_nothing() {
        let mut w = Watches::new();
        assert!(w.add(TARGET.protocol, 100, 0..=NEWS as u64).is_err());
        assert_eq!(w.note(TARGET).unwrap().count(), 0);
        let key = w.add(TARGET.protocol, 100, [].into_iter()).unwrap();
        for handle in (1..).take(NEWS) {
            assert!(w.note(Target { handle, ..TARGET }).is_ok());
        }
        let one_more = Target {
            handle: 9999,
            ..TARGET
        };
        assert!(w.note(one_more).is_err() && w.note(TARGET).is_ok());
        w.gone(TARGET);
        assert!(w.note(one_more).is_ok());
        assert_eq!(w.next(key), Ok(2));
    }

    #[test]
    fn changes_are_found_by_when_they_were() {
        let mut c = Changes::new();
        c.note(1);
        c.note(2);
        let before = c.count();
        assert_eq!(c.since(before).count(), 0);
        for handle in [3, 1, 4, 3] {
            c.note(handle);
        }
        c.forget(4);
        let mut changed: Vec<_> = c.since(before).collect();
        changed.sort_unstable();
        assert_eq!(changed, [1, 3]);
    }

    #[test]
    fn every_open_handle_has_a_place() {
        let mut c = Changes::new();
        let open = ENTRIES as u64;
        for handle in 1..=2 * open {
            c.forget(handle.saturating_sub(open));
            c.note(handle);
        }
        assert_eq!(c.since(0).count(), ENTRIES);
    }
}
