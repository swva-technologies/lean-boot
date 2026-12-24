// SPDX-License-Identifier: MIT
//! Page tables that map each address to itself.
//!
//! The granule is 4 KiB and an address has 39 bits, so there are three levels: an entry
//! covers 1 GiB, 2 MiB or 4 KiB. A range gets the largest entries that fit it, and one that
//! is only partly changed later is divided. The tables come from a fixed supply.

/// Bytes in a page.
pub const PAGE: u64 = 4096;
/// The first address that cannot be mapped.
pub const LIMIT: u64 = 1 << 39;
/// Entries in a table.
const ENTRIES: usize = 512;

/// One table.
#[repr(C, align(4096))]
#[derive(Clone)]
pub struct Table([u64; ENTRIES]);

impl Table {
    /// A table that maps nothing.
    pub const EMPTY: Self = Self([0; ENTRIES]);
}

/// How a range may be used. No range can be written and executed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    /// Read and executed.
    Code,
    /// Read.
    Constants,
    /// Read and written.
    Data,
    /// The registers of a device: read and written, neither cached nor reordered.
    Device,
}

/// Why a range cannot be mapped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// It is not made of whole pages below [`LIMIT`].
    Range,
    /// All tables are used.
    Full,
}

/// Entry bits (Arm ARM, D8.3): the entry is valid.
const VALID: u64 = 1;
/// The entry names a table, or in the last level a page.
const TABLE: u64 = 1 << 1;
/// Writes fault.
const READ_ONLY: u64 = 1 << 7;
/// Shared with the other processors and with devices that see the caches.
const INNER_SHAREABLE: u64 = 3 << 8;
/// The entry has been used, so that using it does not fault.
const ACCESSED: u64 = 1 << 10;
/// EL1 may not execute.
const NOT_EXECUTED: u64 = 1 << 53;
/// EL0 may not execute.
const NOT_EXECUTED_BELOW: u64 = 1 << 54;
/// The bits of an entry that hold an address.
const ADDRESS: u64 = (1 << 48) - PAGE;

/// What each memory type of an entry means, for `MAIR_EL1`: type 0 is normal memory,
/// cached with write-back; type 1 is device memory, `nGnRE`.
pub const MEMORY_TYPES: u64 = 0x04ff;
/// Selects type 1.
const DEVICE_TYPE: u64 = 1 << 2;

impl Access {
    /// The bits of an entry that say this.
    const fn bits(self) -> u64 {
        let normal = VALID | INNER_SHAREABLE | ACCESSED | NOT_EXECUTED_BELOW;
        match self {
            Self::Code => normal | READ_ONLY,
            Self::Constants => normal | READ_ONLY | NOT_EXECUTED,
            Self::Data => normal | NOT_EXECUTED,
            Self::Device => normal | NOT_EXECUTED | DEVICE_TYPE,
        }
    }

    /// Reads the bits back. `None` if they are not exactly those of one kind.
    fn of(entry: u64) -> Option<Self> {
        [Self::Code, Self::Constants, Self::Data, Self::Device]
            .into_iter()
            .find(|access| access.bits() == entry & !ADDRESS & !TABLE)
    }
}

/// A level of the tables.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Level {
    Gigabyte,
    TwoMegabytes,
    Page,
}

impl Level {
    /// The number of low address bits an entry covers.
    const fn shift(self) -> u32 {
        match self {
            Self::Gigabyte => 30,
            Self::TwoMegabytes => 21,
            Self::Page => 12,
        }
    }

    /// The bytes an entry covers.
    const fn size(self) -> u64 {
        1 << self.shift()
    }

    /// The level below.
    const fn below(self) -> Option<Self> {
        match self {
            Self::Gigabyte => Some(Self::TwoMegabytes),
            Self::TwoMegabytes => Some(Self::Page),
            Self::Page => None,
        }
    }

    /// The entry of a table that covers an address.
    fn index(self, address: u64) -> usize {
        // Nine bits always fit.
        usize::try_from((address >> self.shift()) & 0x1ff).unwrap_or(0)
    }

    /// Whether an entry of this level names another table.
    fn is_table(self, entry: u64) -> bool {
        self != Self::Page && entry & (VALID | TABLE) == VALID | TABLE
    }

    /// The entry that maps an address to itself.
    fn leaf(self, address: u64, access: Option<Access>) -> u64 {
        let kind = if self == Self::Page { TABLE } else { 0 };
        access.map_or(0, |access| address | kind | access.bits())
    }
}

/// Tables under construction. They must not be in use yet: changing a live entry takes
/// more care than this.
pub struct Tables<'m> {
    /// The supply. The first is the root.
    supply: &'m mut [Table],
    /// The address of the first.
    base: u64,
    /// How many are used.
    used: usize,
}

impl<'m> Tables<'m> {
    /// Starts with nothing mapped. `base` is the address of `supply`.
    pub fn new(supply: &'m mut [Table], base: u64) -> Result<Self, Refusal> {
        *supply.first_mut().ok_or(Refusal::Full)? = Table::EMPTY;
        if !base.is_multiple_of(PAGE) || base >= LIMIT {
            return Err(Refusal::Range);
        }
        Ok(Self {
            supply,
            base,
            used: 1,
        })
    }

    /// The address of the root.
    #[must_use]
    pub const fn root(&self) -> u64 {
        self.base
    }

    /// How many tables are used.
    #[must_use]
    pub const fn used(&self) -> usize {
        self.used
    }

    /// Maps the addresses from `start` to `end` to themselves, or takes them out of the
    /// map. What the range was before does not matter.
    pub fn set(&mut self, start: u64, end: u64, access: Option<Access>) -> Result<(), Refusal> {
        if !start.is_multiple_of(PAGE) || !end.is_multiple_of(PAGE) || end > LIMIT {
            return Err(Refusal::Range);
        }
        self.fill(0, Level::Gigabyte, (start, end), access)
    }

    /// Does the part of [`Self::set`] that is in one table. The range is not larger than
    /// what the table covers.
    fn fill(
        &mut self,
        table: usize,
        level: Level,
        (mut start, end): (u64, u64),
        access: Option<Access>,
    ) -> Result<(), Refusal> {
        while start < end {
            let first = start & !level.size().wrapping_sub(1);
            let next = first.wrapping_add(level.size());
            let index = level.index(start);
            match level.below() {
                Some(below) if start != first || end < next => {
                    let inner = self.inner(table, index, level, below, first)?;
                    self.fill(inner, below, (start, end.min(next)), access)?;
                }
                _ => *self.entry(table, index)? = level.leaf(first, access),
            }
            start = next;
        }
        Ok(())
    }

    /// The table an entry names. If it names none, takes a new one that maps the same.
    fn inner(
        &mut self,
        table: usize,
        index: usize,
        level: Level,
        below: Level,
        first: u64,
    ) -> Result<usize, Refusal> {
        let old = *self.entry(table, index)?;
        if level.is_table(old) {
            return self.named(old).ok_or(Refusal::Range);
        }
        let new = self.used;
        let access = Access::of(old);
        let entries = &mut self.supply.get_mut(new).ok_or(Refusal::Full)?.0;
        for (entry, i) in entries.iter_mut().zip(0_u64..) {
            *entry = below.leaf(first | i << below.shift(), access);
        }
        self.used = new.saturating_add(1);
        let offset = u64::try_from(new).map_err(|_| Refusal::Full)?;
        let address = self.base.saturating_add(offset.saturating_mul(PAGE));
        *self.entry(table, index)? = address | VALID | TABLE;
        Ok(new)
    }

    /// An entry.
    fn entry(&mut self, table: usize, index: usize) -> Result<&mut u64, Refusal> {
        let table = self.supply.get_mut(table).ok_or(Refusal::Full)?;
        table.0.get_mut(index).ok_or(Refusal::Range)
    }

    /// Which table an entry names.
    fn named(&self, entry: u64) -> Option<usize> {
        let offset = (entry & ADDRESS).checked_sub(self.base)?;
        usize::try_from(offset.checked_div(PAGE)?).ok()
    }

    /// Walks the tables as the processor does. Says how an address may be used, if it is
    /// mapped to itself by a well-formed entry, and otherwise `None`.
    #[must_use]
    pub fn access(&self, address: u64) -> Option<Access> {
        if address >= LIMIT {
            return None;
        }
        let mut table = 0;
        let mut level = Level::Gigabyte;
        loop {
            let entry = *self.supply.get(table)?.0.get(level.index(address))?;
            if level.is_table(entry) {
                table = self.named(entry)?;
                level = level.below()?;
                continue;
            }
            let access = Access::of(entry)?;
            let first = address & !level.size().wrapping_sub(1);
            return (entry == level.leaf(first, Some(access))).then_some(access);
        }
    }

    /// Whether every page from `start` to `end` may be used in this way.
    #[must_use]
    pub fn all(&self, start: u64, end: u64, access: Option<Access>) -> bool {
        let mut page = start & !PAGE.wrapping_sub(1);
        while page < end {
            if self.access(page) != access {
                return false;
            }
            let Some(next) = page.checked_add(PAGE) else {
                return false;
            };
            page = next;
        }
        true
    }
}

#[cfg(test)]
#[allow(
    clippy::unwrap_used,
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing
)]
mod tests {
    extern crate std;
    use super::*;
    use std::vec;

    const BASE: u64 = 0x7000_0000;
    const KINDS: [Option<Access>; 5] = [
        None,
        Some(Access::Code),
        Some(Access::Constants),
        Some(Access::Data),
        Some(Access::Device),
    ];

    /// Random ranges, set one over another, against a list of what each page should be.
    #[test]
    fn agrees_with_a_list_of_pages() {
        // 2 GiB around a boundary of 1 GiB, in steps that are no multiple of anything.
        const FIRST: u64 = 0x3000_0000;
        const PAGES: u64 = 1 << 19;
        let mut supply = vec![Table::EMPTY; 600];
        let mut tables = Tables::new(&mut supply, BASE).unwrap();
        let mut list = vec![None; usize::try_from(PAGES).unwrap()];
        let mut seed: u64 = 20_261_224;
        let mut random = |bound: u64| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) % bound
        };
        for _ in 0..200 {
            let round = [1, 512, 1 << 18][usize::try_from(random(3)).unwrap()];
            let start = random(PAGES) / round * round;
            let count = (random(4 * round) + 1).min(PAGES - start);
            let access = KINDS[usize::try_from(random(5)).unwrap()];
            let address = |page| FIRST + page * PAGE;
            tables
                .set(address(start), address(start + count), access)
                .unwrap();
            let range = usize::try_from(start).unwrap()..usize::try_from(start + count).unwrap();
            list[range].fill(access);
        }
        for (page, access) in (0..).zip(&list) {
            assert_eq!(tables.access(FIRST + page * PAGE), *access);
        }
        assert_eq!(tables.access(FIRST - PAGE), None);
        assert_eq!(tables.access(FIRST + PAGES * PAGE), None);
    }

    #[test]
    fn uses_the_largest_entries() {
        let mut supply = vec![Table::EMPTY; 3];
        let mut tables = Tables::new(&mut supply, BASE).unwrap();
        tables.set(1 << 30, 5 << 30, Some(Access::Data)).unwrap();
        assert_eq!(tables.used(), 1);
        tables
            .set(5 << 30, (5 << 30) + (6 << 20), Some(Access::Data))
            .unwrap();
        assert_eq!(tables.used(), 2);
        tables
            .set((5 << 30) + PAGE, (5 << 30) + 2 * PAGE, None)
            .unwrap();
        assert_eq!(tables.used(), 3);
        assert_eq!(tables.set(PAGE, 2 * PAGE, None), Err(Refusal::Full));
    }

    #[test]
    fn refuses_what_it_cannot_map() {
        let mut supply = vec![Table::EMPTY; 3];
        assert!(Tables::new(&mut supply, 8).is_err());
        let mut tables = Tables::new(&mut supply, BASE).unwrap();
        for (start, end) in [(1, PAGE), (0, PAGE + 1), (0, LIMIT + PAGE)] {
            assert_eq!(tables.set(start, end, None), Err(Refusal::Range));
        }
    }

    /// The bits are those of the architecture: a write needs bit 7 clear and execution at
    /// EL1 needs bit 53 clear.
    #[test]
    fn nothing_is_written_and_executed() {
        for access in KINDS.into_iter().flatten() {
            let bits = access.bits();
            assert!(bits & 1 << 7 != 0 || bits & 1 << 53 != 0);
            assert_eq!(
                bits & 1 << 7 == 0,
                matches!(access, Access::Data | Access::Device)
            );
            assert_eq!(bits & 1 << 53 == 0, access == Access::Code);
        }
    }
}
