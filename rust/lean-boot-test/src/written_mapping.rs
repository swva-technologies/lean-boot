// SPDX-License-Identifier: MIT
//! Page tables written directly in Rust. They exist only to be compared with the proved ones, in
//! answers and in instructions; nothing else may use them.

use lean_boot_mapping::{Firmware, LIMIT, Need, PAGE, Refusal, TABLES, Use};

use crate::mapping::{BEFORE, Calls, ENTRIES, Maps, Space};

/// The entry is valid.
const VALID: u64 = 1;
/// The entry names a table, or in the last level a page.
const TABLE: u64 = 1 << 1;
/// The bits of an entry that hold an address.
const ADDRESS: u64 = (1 << 48) - PAGE;
/// The entries for each use: used, shared, and never executed at EL0.
const OPEN: u64 = 0x0040_0000_0000_0701;
/// This cannot be written.
const CODE: u64 = OPEN | 1 << 7;
/// This cannot be executed either.
const CONSTANTS: u64 = CODE | NOT_EXECUTED;
/// This can be written.
const DATA: u64 = OPEN | NOT_EXECUTED;
/// This is of the memory type for devices.
const DEVICE: u64 = DATA | 1 << 2;
/// EL1 may not execute.
const NOT_EXECUTED: u64 = 1 << 53;
/// The low address bits that an entry of each level covers.
const SHIFTS: [u32; 3] = [30, 21, 12];
/// The most ranges of RAM.
const RANGES: usize = 256;

/// How far the calls have come.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Stage {
    Telling,
    Hiding,
    Ready,
    Closed,
}

/// Addresses from the first on, before the second.
type Span = (u64, u64);

/// The page tables.
pub(crate) struct Direct<'s> {
    tables: &'s mut [[u64; ENTRIES]; TABLES],
    root: u64,
    used: usize,
    firmware: Firmware,
    ram: [Span; RANGES],
    ranges: usize,
    stage: Stage,
}

/// The page tables, to replay.
pub(crate) struct Written;

impl Maps for Written {
    type Tables<'s> = Direct<'s>;
    fn start<'s>(space: &'s mut Space, base: u64, firmware: &Firmware) -> Direct<'s> {
        let f = firmware;
        let good = f.code < f.constants
            && f.constants <= f.data
            && f.data <= f.guard
            && f.guard <= f.stack
            && f.stack <= f.end
            && f.end <= LIMIT
            && base.is_multiple_of(PAGE)
            && base <= LIMIT / 2;
        let [root, ..] = &mut space.tables;
        root.fill(0);
        Direct {
            tables: &mut space.tables,
            root: base.wrapping_add(BEFORE),
            used: 1,
            firmware: *f,
            ram: [(0, 0); _],
            ranges: 0,
            stage: if good { Stage::Telling } else { Stage::Closed },
        }
    }
}

/// The addresses of the pages that a range touches. It has a byte. `None` if it wraps.
fn touched(start: u64, length: u64) -> Option<Span> {
    let last = start.checked_add(length.checked_sub(1)?)?;
    let end = (last & !PAGE.wrapping_sub(1)).checked_add(PAGE);
    // The last page there is ends at an address that has no number, and nothing ends there.
    Some((start & !PAGE.wrapping_sub(1), end.unwrap_or(u64::MAX)))
}

/// Whether two ranges share a page.
const fn meet(a: Span, b: Span) -> bool {
    a.0 < b.1 && b.0 < a.1
}

/// The entry of a table that covers an address.
fn index(address: u64, shift: u32) -> usize {
    // Nine bits always fit.
    usize::try_from(address.checked_shr(shift).unwrap_or(0) & 0x1ff).unwrap_or(0)
}

/// The bytes that an entry covers.
const fn size(shift: u32) -> u64 {
    1_u64.wrapping_shl(shift)
}

/// The entry that maps an address to itself, or nothing.
const fn leaf(address: u64, shift: u32, bits: u64) -> u64 {
    match (bits, shift) {
        (0, _) => 0,
        (_, 12) => address | bits | TABLE,
        _ => address | bits,
    }
}

impl Direct<'_> {
    /// The table that an entry names, if it names one.
    fn named(&self, entry: u64, shift: u32) -> Option<usize> {
        if shift == 12 || entry & (VALID | TABLE) != VALID | TABLE {
            return None;
        }
        let offset = (entry & ADDRESS).checked_sub(self.root)?;
        usize::try_from(offset.checked_div(PAGE)?).ok()
    }

    /// An entry.
    fn entry(&mut self, table: usize, address: u64, shift: u32) -> Option<&mut u64> {
        self.tables.get_mut(table)?.get_mut(index(address, shift))
    }

    /// Divides entries until one starts at an address.
    fn cut(&mut self, edge: u64) -> Option<()> {
        let mut table = 0;
        for (shift, below) in SHIFTS.into_iter().zip([21, 12]) {
            if edge.is_multiple_of(size(shift)) {
                break;
            }
            let old = *self.entry(table, edge, shift)?;
            if let Some(next) = self.named(old, shift) {
                table = next;
                continue;
            }
            let new = self.used;
            let first = edge & !size(shift).wrapping_sub(1);
            let bits = old & !ADDRESS;
            for (entry, i) in self.tables.get_mut(new)?.iter_mut().zip(0_u64..) {
                *entry = leaf(first | i.wrapping_shl(below), below, bits);
            }
            self.used = new.saturating_add(1);
            let offset = u64::try_from(new).ok()?.checked_mul(PAGE)?;
            let link = self.root.checked_add(offset)? | VALID | TABLE;
            *self.entry(table, edge, shift)? = link;
            table = new;
        }
        Some(())
    }

    /// Divides entries until one starts at each of some addresses.
    fn cuts(&mut self, edges: &[u64]) -> Result<(), Refusal> {
        let cut = edges.iter().try_for_each(|&edge| self.cut(edge));
        cut.ok_or(Refusal::Full)
    }

    /// Fills whole entries, from one end that was cut to the other.
    fn fill(&mut self, table: usize, level: usize, (mut at, end): Span, bits: u64) {
        let Some(&shift) = SHIFTS.get(level) else {
            return;
        };
        while at < end {
            let next = (at & !size(shift).wrapping_sub(1)).wrapping_add(size(shift));
            let Some(entry) = self.entry(table, at, shift) else {
                return;
            };
            let old = *entry;
            if let Some(inner) = self.named(old, shift) {
                self.fill(inner, level.saturating_add(1), (at, end.min(next)), bits);
            } else if let Some(entry) = self.entry(table, at, shift) {
                *entry = leaf(at, shift, bits);
            }
            at = next;
        }
    }

    /// Gives a range another use, if there is room for the tables.
    fn change(&mut self, span: Span, bits: u64) -> Result<(), Refusal> {
        if span.0 < span.1 {
            self.cuts(&[span.0, span.1])?;
            self.fill(0, 0, span, bits);
        }
        Ok(())
    }

    /// Whether every page of a range passes a test on its bits.
    fn each(&self, (mut at, end): Span, test: impl Fn(u64) -> bool) -> bool {
        if end > LIMIT {
            return false;
        }
        while at < end {
            let (mut table, mut found) = (0, None);
            for shift in SHIFTS {
                let entries = self.tables.get(table);
                let Some(&entry) = entries.and_then(|t| t.get(index(at, shift))) else {
                    return false;
                };
                if let Some(next) = self.named(entry, shift) {
                    table = next;
                    continue;
                }
                found = Some((entry & !ADDRESS & !TABLE, shift));
                break;
            }
            let Some((bits, shift)) = found else {
                return false;
            };
            if !test(bits) {
                return false;
            }
            at = (at & !size(shift).wrapping_sub(1)).wrapping_add(size(shift));
        }
        true
    }

    /// The firmware.
    const fn own(&self) -> Span {
        (self.firmware.code, self.firmware.end)
    }

    /// Whether registers are enough, and apart from the RAM and the firmware.
    fn fit(&self, a: u64, n: u64, least: u64, align: u64) -> Result<Span, Refusal> {
        if n == 0 || n < least || !a.is_multiple_of(align) {
            return Err(Refusal::Unfit);
        }
        let pages = touched(a, n).ok_or(Refusal::Range)?;
        let ram = self.ram.get(..self.ranges).unwrap_or_default();
        if meet(pages, self.own()) || ram.iter().any(|&ram| meet(pages, ram)) {
            return Err(Refusal::InRam);
        }
        Ok(pages)
    }

    /// The addresses of pages that can be a program's.
    fn programs(&self, start: u64, pages: u64) -> Result<Span, Refusal> {
        if self.stage != Stage::Ready {
            return Err(Refusal::Order);
        }
        let end = pages.checked_mul(PAGE).and_then(|n| start.checked_add(n));
        let end = end.filter(|&end| end > start && end <= LIMIT && start.is_multiple_of(PAGE));
        let span = (start, end.ok_or(Refusal::Range)?);
        if meet(span, self.own()) || !self.each(span, |bits| bits != 0 && bits != DEVICE) {
            return Err(Refusal::Range);
        }
        Ok(span)
    }
}

impl Calls for Direct<'_> {
    fn ram(&mut self, start: u64, length: u64) -> Result<(), Refusal> {
        if length == 0 {
            return Ok(());
        }
        let pages = touched(start, length).ok_or(Refusal::Range)?;
        let Some(range) = self.ram.get_mut(self.ranges) else {
            self.stage = Stage::Closed;
            return Err(Refusal::Full);
        };
        *range = pages;
        self.ranges = self.ranges.saturating_add(1);
        if self.stage != Stage::Telling {
            return Err(Refusal::Order);
        }
        // Whole pages only. The end of a range that ends where addresses do is past the limit.
        let end = start
            .checked_add(length)
            .map(|end| end & !PAGE.wrapping_sub(1));
        let end = end.filter(|&end| end <= LIMIT).ok_or(Refusal::Range)?;
        self.change((start.next_multiple_of(PAGE), end), DATA)
    }

    fn hide(&mut self, start: u64, length: u64) -> Result<(), Refusal> {
        if length == 0 {
            return Ok(());
        }
        let (first, end) = touched(start, length).ok_or(Refusal::Range)?;
        if self.stage >= Stage::Ready {
            return Err(Refusal::Order);
        }
        self.stage = Stage::Hiding;
        self.change((first, end.min(LIMIT)), 0)
    }

    fn place(&mut self, start: u64, length: u64) -> Result<(), Refusal> {
        if self.stage >= Stage::Ready {
            return Err(Refusal::Order);
        }
        let data = |bits| bits == DATA;
        if !self.each(self.own(), data) {
            return Err(Refusal::Firmware);
        }
        let tree = touched(start, length).ok_or(Refusal::Tree)?;
        if meet(tree, self.own()) || !self.each(tree, data) {
            return Err(Refusal::Tree);
        }
        let f = self.firmware;
        self.cuts(&[f.code, f.constants, f.data, f.guard, f.stack, f.end])?;
        self.fill(0, 0, (f.code, f.constants), CODE);
        self.fill(0, 0, (f.constants, f.data), CONSTANTS);
        self.fill(0, 0, (f.guard, f.stack), 0);
        self.stage = Stage::Ready;
        Ok(())
    }

    fn device(&mut self, a: u64, n: u64, least: u64, align: u64) -> Result<(), Refusal> {
        if self.stage != Stage::Ready {
            return Err(Refusal::Order);
        }
        let pages = self.fit(a, n, least, align)?;
        if pages.1 > LIMIT {
            return Err(Refusal::Range);
        }
        self.change(pages, DEVICE)
    }

    fn apart(&mut self, a: u64, n: u64, least: u64, align: u64) -> bool {
        self.stage != Stage::Closed && self.fit(a, n, least, align).is_ok()
    }

    fn divide(&mut self, start: u64, pages: u64) -> Result<(), Refusal> {
        let (first, end) = self.programs(start, pages)?;
        self.cuts(&[first, end])
    }

    fn permit(&mut self, start: u64, pages: u64, purpose: Use) -> Result<(), Refusal> {
        let span = self.programs(start, pages)?;
        let bits = match purpose {
            Use::Open => OPEN,
            Use::Code => CODE,
            Use::Constants => CONSTANTS,
            Use::Data => DATA,
        };
        self.change(span, bits)
    }

    fn usable(&mut self, start: u64, length: u64, need: Need) -> bool {
        if length == 0 {
            return true;
        }
        touched(start, length).is_some_and(|pages| {
            self.each(pages, |bits| match need {
                Need::Read => bits != 0 && bits != DEVICE,
                Need::Write => bits == OPEN || bits == DATA,
                Need::Execute => bits == OPEN || bits == CODE,
                Need::Data => bits == DATA,
                Need::Open => bits == OPEN,
                Need::Device => bits == DEVICE,
            })
        })
    }

    fn entries(&self) -> (&[u64], u64) {
        (self.tables.as_flattened(), self.root)
    }

    fn used(&self) -> usize {
        self.used
    }
}
