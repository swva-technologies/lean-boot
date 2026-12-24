// SPDX-License-Identifier: MIT
//! The memory map written directly in Rust. It exists only to be compared with the proved
//! one, in answers and in instructions; nothing else may use it.

use lean_boot_memory::{Entry, Kind, Place, Refusal};

use crate::memory::{Calls, Maps, Prepare, Space, replayed};

/// Pages in the address space.
const PAGES: u64 = 1 << 52;
/// The bytes of a page.
const PAGE: u64 = 4096;

/// Whose pages are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Owner {
    Free,
    Own,
    Pages,
    Block,
}

/// Pages that lie together and are alike.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Run {
    first: u64,
    stop: u64,
    kind: Kind,
    owner: Owner,
    /// The bytes or pages asked for, where they must be known, or 0.
    asked: u64,
}

impl Run {
    /// A run for places that hold none.
    pub(crate) const NONE: Self = Self::free(0, 0);

    const fn free(first: u64, stop: u64) -> Self {
        Self {
            first,
            stop,
            kind: Kind::FREE,
            owner: Owner::Free,
            asked: 0,
        }
    }

    /// Whether the run after this one is part of it.
    fn joins(&self, next: &Self) -> bool {
        self.stop == next.first
            && self.kind == next.kind
            && self.owner == next.owner
            && self.asked == 0
            && next.asked == 0
    }
}

/// How many pages a kind is given out in.
const fn grain(kind: Kind) -> u64 {
    match kind {
        Kind::RESERVED | Kind::RUNTIME_CODE | Kind::RUNTIME_DATA | Kind::ACPI_NVS => 16,
        _ => 1,
    }
}

/// Whether a program may ask for a kind.
const fn askable(kind: Kind) -> bool {
    matches!(kind.0, 0..=6 | 9 | 10 | 0x7000_0000..)
}

/// The map.
pub(crate) struct Table<'s, const N: usize> {
    runs: &'s mut [Run; N],
    count: usize,
    key: u64,
    ended: bool,
}

impl<const N: usize> Table<'_, N> {
    fn runs(&self) -> &[Run] {
        self.runs.get(..self.count).unwrap_or_default()
    }

    /// Fails if the key cannot go up or there is no room for so many more runs.
    fn room(&self, more: usize) -> Result<(), Refusal> {
        if self.key < u64::MAX && self.count.saturating_add(more) <= N {
            Ok(())
        } else {
            Err(Refusal::OutOfResources)
        }
    }

    /// Puts a run at place `at`, and moves the later ones. There is room.
    fn insert(&mut self, at: usize, run: Run) {
        self.runs.copy_within(at..self.count, at.saturating_add(1));
        self.count = self.count.saturating_add(1);
        self.put(at, run);
    }

    fn put(&mut self, at: usize, run: Run) {
        if let Some(place) = self.runs.get_mut(at) {
            *place = run;
        }
    }

    /// Joins the run at place `at` to the one before it, if they are alike.
    fn join(&mut self, at: usize) {
        let before = at.checked_sub(1).and_then(|i| self.runs().get(i)).copied();
        if let (Some(before), Some(run)) = (before, self.runs().get(at).copied())
            && before.joins(&run)
        {
            self.put(
                at.saturating_sub(1),
                Run {
                    stop: run.stop,
                    ..before
                },
            );
            self.runs.copy_within(at.saturating_add(1)..self.count, at);
            self.count = self.count.saturating_sub(1);
        }
    }

    /// Replaces part of the run at place `at`.
    fn replace(&mut self, at: usize, run: Run, new: Run) -> Result<(), Refusal> {
        let (before, after) = (run.first < new.first, new.stop < run.stop);
        self.room(usize::from(before).saturating_add(usize::from(after)))?;
        let mut place = at;
        self.put(at, new);
        if after {
            let first = new.stop;
            self.insert(at.saturating_add(1), Run { first, ..run });
        }
        if before {
            let stop = new.first;
            self.insert(at, Run { stop, ..run });
            place = place.saturating_add(1);
        }
        self.join(place.saturating_add(1));
        self.join(place);
        self.key = self.key.saturating_add(1);
        Ok(())
    }

    /// The last run that is good, and its place.
    fn last(&self, good: impl Fn(&Run) -> bool) -> Option<(usize, Run)> {
        let at = self.runs().iter().rposition(good)?;
        Some((at, *self.runs().get(at)?))
    }

    fn give(
        &mut self,
        kind: Kind,
        owner: Owner,
        place: Place,
        count: u64,
        asked: u64,
    ) -> Result<u64, Refusal> {
        let grain = grain(kind);
        let exact = place.mode == 2;
        let missing = if exact {
            Refusal::NotFound
        } else {
            Refusal::OutOfResources
        };
        let count = count.checked_next_multiple_of(grain).ok_or(missing)?;
        // No byte is above the address, so a page counts if all of it is not.
        let limit = match place.mode {
            0 => PAGES,
            _ => place
                .address
                .checked_add(1)
                .map_or(PAGES, |bytes| bytes / PAGE),
        };
        let wanted = place.address / PAGE;
        let possible = place.address.is_multiple_of(PAGE) && wanted.is_multiple_of(grain);
        let spot = |run: &Run| {
            if run.owner != Owner::Free {
                return None;
            }
            let first = if exact {
                let end = wanted.checked_add(count)?;
                (possible && end <= run.stop).then_some(wanted)?
            } else {
                let room = run.stop.min(limit).checked_sub(count)?;
                room & !grain.wrapping_sub(1)
            };
            (first != 0 && run.first <= first).then_some(first)
        };
        let (at, run) = self.last(|run| spot(run).is_some()).ok_or(missing)?;
        let first = spot(&run).ok_or(missing)?;
        let new = Run {
            first,
            stop: first.saturating_add(count),
            kind,
            owner,
            asked,
        };
        self.replace(at, run, new)?;
        Ok(first.saturating_mul(PAGE))
    }

    const fn live(&self) -> Result<(), Refusal> {
        if self.ended {
            Err(Refusal::Ended)
        } else {
            Ok(())
        }
    }

    pub(crate) fn allocate_pages(
        &mut self,
        kind: Kind,
        place: Place,
        count: u64,
    ) -> Result<u64, Refusal> {
        self.live()?;
        if !askable(kind) || count == 0 || place.mode > 2 {
            return Err(Refusal::InvalidParameter);
        }
        let asked = if grain(kind) == 1 { 0 } else { count };
        self.give(kind, Owner::Pages, place, count, asked)
    }

    pub(crate) fn allocate_pool(&mut self, kind: Kind, bytes: u64) -> Result<u64, Refusal> {
        self.live()?;
        if !askable(kind) {
            return Err(Refusal::InvalidParameter);
        }
        let bytes = bytes.max(1);
        self.give(kind, Owner::Block, Place::ANY, bytes.div_ceil(PAGE), bytes)
    }

    pub(crate) fn free_pages(&mut self, address: u64, count: u64) -> Result<(), Refusal> {
        self.live()?;
        if !address.is_multiple_of(PAGE) || count == 0 {
            return Err(Refusal::InvalidParameter);
        }
        let first = address / PAGE;
        let (at, run) = self
            .last(|run| run.owner == Owner::Pages && run.first <= first && first < run.stop)
            .ok_or(Refusal::NotFound)?;
        if run.asked != 0 {
            if first != run.first || count != run.asked {
                return Err(Refusal::InvalidParameter);
            }
            return self.replace(at, run, Run::free(run.first, run.stop));
        }
        let stop = first.checked_add(count).filter(|&stop| stop <= run.stop);
        self.replace(at, run, Run::free(first, stop.ok_or(Refusal::NotFound)?))
    }

    pub(crate) fn free_pool(&mut self, address: u64) -> Result<(), Refusal> {
        self.live()?;
        let (at, run) = self
            .last(|run| run.owner == Owner::Block && Some(address) == run.first.checked_mul(PAGE))
            .ok_or(Refusal::InvalidParameter)?;
        self.replace(at, run, Run::free(run.first, run.stop))
    }

    pub(crate) fn exit(&mut self, key: u64) -> Result<(), Refusal> {
        self.live()?;
        if key != self.key {
            return Err(Refusal::InvalidParameter);
        }
        self.ended = true;
        Ok(())
    }

    pub(crate) fn count(&self) -> u64 {
        u64::try_from(self.count).unwrap_or(u64::MAX)
    }

    pub(crate) const fn key(&self) -> u64 {
        self.key
    }

    pub(crate) fn entry(&mut self, i: u64) -> Option<Entry> {
        let run = self.runs().get(usize::try_from(i).ok()?)?;
        let runtime = matches!(run.kind, Kind::RUNTIME_CODE | Kind::RUNTIME_DATA);
        Some(Entry {
            kind: run.kind,
            start: run.first.saturating_mul(PAGE),
            pages: run.stop.saturating_sub(run.first),
            attributes: if runtime { 1 << 63 | 8 } else { 8 },
        })
    }
}

/// A map that is being set up.
pub(crate) struct Making<'s, const N: usize>(Table<'s, N>);

impl<'s, const N: usize> Making<'s, N> {
    pub(crate) fn add(mut self, start: u64, length: u64) -> Result<Self, Refusal> {
        let end = u128::from(start).saturating_add(u128::from(length));
        let end = u64::try_from(end >> PAGE.ilog2()).unwrap_or(u64::MAX);
        let first = start.div_ceil(PAGE);
        if end <= first {
            return Ok(self);
        }
        let table = &mut self.0;
        let at = table.runs().partition_point(|run| run.first < first);
        let before = at.checked_sub(1).and_then(|i| table.runs().get(i));
        let overlaps = before.is_some_and(|run| first < run.stop)
            || table.runs().get(at).is_some_and(|run| run.first < end);
        if overlaps || PAGES < end {
            return Err(Refusal::InvalidParameter);
        }
        table.room(1)?;
        table.insert(at, Run::free(first, end));
        table.join(at.saturating_add(1));
        table.join(at);
        table.key = table.key.saturating_add(1);
        Ok(self)
    }

    pub(crate) fn take(mut self, start: u64, length: u64, kind: Kind) -> Result<Self, Refusal> {
        if !askable(kind) || matches!(kind, Kind::RUNTIME_CODE | Kind::RUNTIME_DATA) {
            return Err(Refusal::InvalidParameter);
        }
        if length == 0 {
            return Ok(self);
        }
        let end = u128::from(start).saturating_add(u128::from(length));
        let mut stop = u64::try_from(end.div_ceil(u128::from(PAGE))).unwrap_or(u64::MAX);
        let first = start / PAGE;
        while let Some((at, run)) = self
            .0
            .last(|run| run.owner == Owner::Free && run.first < stop && first < run.stop)
            && first < stop
        {
            let new = Run {
                first: run.first.max(first),
                stop: run.stop.min(stop),
                kind,
                owner: Owner::Own,
                asked: 0,
            };
            self.0.replace(at, run, new)?;
            stop = new.first;
        }
        Ok(self)
    }

    pub(crate) fn done(self) -> Table<'s, N> {
        self.0
    }
}

/// The map in Rust.
pub(crate) struct Written;

impl Maps for Written {
    type Prepare<'s, const W: usize, const N: usize> = Making<'s, N>;
    fn start<const W: usize, const N: usize>(space: &mut Space) -> Option<Making<'_, N>> {
        Some(Making(Table {
            runs: space.runs.first_chunk_mut()?,
            count: 0,
            key: 0,
            ended: false,
        }))
    }
}

replayed!(Making, Table, N);
