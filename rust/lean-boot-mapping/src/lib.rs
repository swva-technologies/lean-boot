// SPDX-License-Identifier: MIT
//! The page tables, which map each address to itself.
//!
//! What is mapped, and how it may be used, is decided by Lean code, `LeanBoot.Core.Mapping`,
//! that `build.rs` compiles and links. It also writes the tables. It is proved to do what
//! `LeanBoot.Spec.Mapping` says, and so to keep every promise of `LeanBoot.Mapping.Promise`:
//! only memory that a program asked for to put code in can be both written and executed, and no
//! device is mapped where there is RAM.
//!
//! This crate decides nothing. One thing is left to it. An entry that comes to name a new table
//! may be one that the processor holds, and then the old one has to be taken out first. So the
//! core fills the new table and says which entry must name it, and [`Tables`] puts that entry
//! in place after every call. In Lean that is `LeanBoot.Core.Mapping.carry`.

#![no_std]
#![allow(unsafe_code)]

use core::ops::Range;

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// Bytes in a page.
pub const PAGE: u64 = 4096;
/// The first address that cannot be mapped.
pub const LIMIT: u64 = 1 << 39;
/// What each memory type of an entry means, for `MAIR_EL1`: type 0 is normal memory,
/// cached with write-back; type 1 is device memory, `nGnRE`.
pub const MEMORY_TYPES: u64 = 0x04ff;
/// Tables there are. Each end of a range of memory needs at most two, and so does each end of
/// a program.
pub const TABLES: usize = 128;

/// Words the core keeps for itself, before the tables.
const OWN: usize = 1536;
/// The bytes before the first table, which is the root.
const BEFORE: u64 = OWN as u64 * 8;
/// Entries in a table.
const ENTRIES: usize = 512;
/// The word where the rows begin that say which entry names each table.
const ROWS: usize = 32;
/// Words of one row.
const EACH: usize = 4;

/// Memory for the tables and for what the core remembers.
#[repr(C, align(4096))]
#[derive(Clone, Debug)]
pub struct Words([u64; OWN + ENTRIES * TABLES]);

impl Words {
    /// Nothing yet.
    pub const EMPTY: Self = Self([0; _]);
}

/// Where the parts of the firmware are. Every address is that of a page, and each part ends
/// where the next begins, or before.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Firmware {
    /// Its code, which comes first.
    pub code: u64,
    /// Its constants.
    pub constants: u64,
    /// Its data.
    pub data: u64,
    /// The page below the stack, which stays out of the map.
    pub guard: u64,
    /// The first address after that page.
    pub stack: u64,
    /// The first address after the firmware.
    pub end: u64,
}

/// What the pages of a program are for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Use {
    /// Read, written and executed: memory that a program asked for to put code in (decision D8).
    Open = 1,
    /// Read and executed.
    Code = 2,
    /// Read.
    Constants = 3,
    /// Read and written.
    Data = 4,
}

/// A question about how a range can be used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Need {
    /// Is it memory?
    Read = 0,
    /// Is it memory that can be written?
    Write = 1,
    /// Is it memory that can be executed?
    Execute = 2,
    /// Is it memory that can be written and not executed?
    Data = 3,
    /// Is it memory that can be written and executed?
    Open = 4,
    /// Is it registers of devices?
    Device = 5,
}

/// Why a call is refused. Nothing is mapped otherwise than before.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The call comes at the wrong time.
    Order,
    /// The range is not one that can be mapped.
    Range,
    /// All tables are used, or there are too many ranges of RAM.
    Full,
    /// The registers are too few, or at an odd address.
    Unfit,
    /// The registers are inside RAM or the firmware.
    InRam,
    /// The firmware is not all in RAM that may be used.
    Firmware,
    /// The device tree is not all in RAM that may be used, or is inside the firmware.
    Tree,
}

/// What tables that are in use need beside plain stores.
#[derive(Clone, Copy, Debug)]
pub struct Live {
    /// Puts a new entry in the place of one that the processor may hold, so that it never holds
    /// both. No access meets the addresses in between.
    pub replace: fn(&mut u64, u64),
    /// Makes the processor drop what it holds of old entries.
    pub flush: fn(),
}

/// The tables.
///
/// All RAM is told first, by [`Self::ram`], then what nobody may map, by [`Self::hide`]. Then
/// [`Self::place`] gives the firmware its rights. Only after that can devices be mapped and
/// programs get memory. The core refuses any other order.
#[derive(Debug)]
pub struct Tables<'m> {
    /// The words of the core.
    words: &'m mut Words,
    /// How to change them, once they are in use.
    live: Option<Live>,
}

// Each call below keeps these promises, which its `SAFETY` comment refers to.
//
// The core touches only the words, and any of its calls may be made on any words. Both facts
// are proved in Lean. It keeps no pointer, and nobody else changes the words meanwhile. The
// processor may read them, and each entry that the core changes while it does is one that Arm
// lets a plain store change: that is `LeanBoot.Mapping.Promise.stores_gentle`.

impl<'m> Tables<'m> {
    /// Starts with nothing mapped, in words that may hold anything.
    pub fn new(words: &'m mut Words, firmware: &Firmware) -> Self {
        let base = words.0.as_ptr().addr() as u64;
        Self::at(words, base, firmware)
    }

    /// The same, for words that the processor would find at the address `base`. If the core
    /// cannot use the address or the parts of the firmware, it refuses every later call.
    pub fn at(words: &'m mut Words, base: u64, firmware: &Firmware) -> Self {
        let mut tables = Self { words, live: None };
        let (w, p) = tables.give();
        // Of an address that is not a page's, the core would not see the rest.
        let page = |address: u64| {
            let page = address.checked_div(PAGE);
            page.filter(|_| address.is_multiple_of(PAGE))
                .unwrap_or(u64::MAX)
        };
        let Firmware {
            code,
            constants,
            data,
            guard,
            stack,
            end,
        } = firmware.map(page);
        // SAFETY: the words are the core's alone, as said above.
        unsafe {
            linked::lean_boot_mapping_start(w, base, code, constants, data, guard, stack, end, p)
        };
        tables
    }

    /// How many words there are, and a pointer to them.
    const fn give(&mut self) -> (u64, *mut u64) {
        const {
            assert!(size_of::<usize>() == size_of::<u64>());
        }
        (self.words.0.len() as u64, self.words.0.as_mut_ptr())
    }

    /// A word, or 0 past the end.
    fn read(&self, at: usize) -> u64 {
        self.words.0.get(at).copied().unwrap_or(0)
    }

    /// One of the first words, as a number of tables.
    fn number(&self, at: usize) -> usize {
        usize::try_from(self.read(at)).unwrap_or(0)
    }

    /// Finishes a change: makes the entries name the tables that are new, and the processor see
    /// what changed. Then reads the answer. This has to happen whatever the answer is.
    fn finish(&mut self) -> Result<(), Refusal> {
        for table in self.number(3)..self.number(2) {
            let row = ROWS.saturating_add(EACH.saturating_mul(table));
            let place = usize::try_from(self.read(row.saturating_add(2))).ok();
            let value = self.read(row.saturating_add(3));
            if let Some(entry) = place.and_then(|place| self.words.0.get_mut(place)) {
                match self.live {
                    Some(live) => (live.replace)(entry, value),
                    None => *entry = value,
                }
            }
        }
        if let Some(live) = self.live {
            (live.flush)();
        }
        match self.read(0) {
            0 => Ok(()),
            1 => Err(Refusal::Order),
            2 => Err(Refusal::Range),
            3 => Err(Refusal::Full),
            4 => Err(Refusal::Unfit),
            5 => Err(Refusal::InRam),
            6 => Err(Refusal::Firmware),
            _ => Err(Refusal::Tree),
        }
    }

    /// The address of the root.
    #[must_use]
    pub fn root(&self) -> u64 {
        self.read(1).wrapping_add(BEFORE)
    }

    /// What the processor reads: the tables one after the other, first the root.
    #[must_use]
    pub fn entries(&self) -> &[u64] {
        self.words.0.get(OWN..).unwrap_or_default()
    }

    /// How many tables are used.
    #[must_use]
    pub fn used(&self) -> usize {
        self.number(2)
    }

    /// From here on the processor reads the tables, and every change is made for it to see.
    pub const fn go_live(&mut self, live: Live) {
        self.live = Some(live);
    }

    /// There is RAM here. Whole pages of it become data.
    ///
    /// # Errors
    ///
    /// The range cannot be mapped, or there are too many. It still counts as RAM.
    pub fn ram(&mut self, start: u64, length: u64) -> Result<(), Refusal> {
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_mapping_ram(w, start, length, p) };
        self.finish()
    }

    /// Nobody may map this memory. No page with a byte of it is mapped as memory from here on.
    ///
    /// # Errors
    ///
    /// The range wraps, or no table is left, or the firmware is placed already.
    pub fn hide(&mut self, start: u64, length: u64) -> Result<(), Refusal> {
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_mapping_hide(w, start, length, p) };
        self.finish()
    }

    /// That was all the memory. The firmware's code and constants can no longer be written, and
    /// nothing but its code can be executed. The range is that of the device tree.
    ///
    /// # Errors
    ///
    /// The firmware or the device tree is not all in RAM, or no table is left.
    pub fn place(&mut self, start: u64, length: u64) -> Result<(), Refusal> {
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_mapping_place(w, start, length, p) };
        self.finish()
    }

    /// Maps the registers of a device. The firmware uses the first `least` bytes of them, and
    /// needs their address to be a multiple of `align`.
    ///
    /// # Errors
    ///
    /// The registers are not so, or their pages have a byte of RAM or of the firmware, or no
    /// table is left.
    pub fn device(
        &mut self,
        start: u64,
        length: u64,
        least: u64,
        align: u64,
    ) -> Result<(), Refusal> {
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_mapping_device(w, start, length, least, align, p) };
        self.finish()
    }

    /// Whether registers are as [`Self::device`] needs them, by all RAM that was told so far.
    /// If so, they can be used before the tables are.
    pub fn apart(&mut self, start: u64, length: u64, least: u64, align: u64) -> bool {
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_mapping_apart(w, start, length, least, align, p) };
        self.read(0) == 0
    }

    /// Makes sure that a later [`Self::permit`] of the same pages finds a table.
    ///
    /// # Errors
    ///
    /// The pages are not all memory apart from the firmware, or no table is left.
    pub fn divide(&mut self, start: u64, pages: u64) -> Result<(), Refusal> {
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_mapping_divide(w, start, pages, p) };
        self.finish()
    }

    /// Gives pages of a program a use.
    ///
    /// # Errors
    ///
    /// The pages are not all memory apart from the firmware, or no table is left.
    pub fn permit(&mut self, start: u64, pages: u64, purpose: Use) -> Result<(), Refusal> {
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_mapping_permit(w, start, pages, purpose as u64, p) };
        self.finish()
    }

    /// Whether every byte of a range can be used in some way. A range that wraps cannot.
    pub fn usable(&mut self, start: u64, length: u64, need: Need) -> bool {
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_mapping_usable(w, start, length, need as u64, p) };
        self.read(0) == 0
    }
}

impl Firmware {
    /// Changes every address.
    fn map(&self, f: impl Fn(u64) -> u64) -> Self {
        Self {
            code: f(self.code),
            constants: f(self.constants),
            data: f(self.data),
            guard: f(self.guard),
            stack: f(self.stack),
            end: f(self.end),
        }
    }

    /// All of it.
    #[must_use]
    pub const fn whole(&self) -> Range<u64> {
        self.code..self.end
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::arithmetic_side_effects)]
mod tests {
    extern crate std;
    use super::*;
    use core::cell::Cell;
    use std::boxed::Box;

    /// In use, an entry that comes to name a table never does so by a plain store, and each
    /// change ends in a flush, also one that is refused.
    #[test]
    fn live_changes_are_made_with_care() {
        std::thread_local! {
            static DONE: Cell<(usize, u32)> = const { Cell::new((0, 0)) };
        }
        const START: u64 = 0x4020_0000;
        let mut words = Box::new(Words::EMPTY);
        let page = |n: u64| START + n * PAGE;
        let firmware = Firmware {
            code: page(0),
            constants: page(1),
            data: page(2),
            guard: page(3),
            stack: page(4),
            end: page(5),
        };
        let mut tables = Tables::at(&mut words, page(2), &firmware);
        tables.ram(0x4000_0000, 2 << 30).unwrap();
        tables.place(page(100), 1).unwrap();
        tables.go_live(Live {
            replace: |entry, new| {
                // It was no link, and now it is one.
                assert!(*entry & 3 != 3 && new & 3 == 3);
                *entry = new;
                DONE.with(|d| d.set((d.get().0 + 1, d.get().1)));
            },
            flush: || DONE.with(|d| d.set((d.get().0, d.get().1 + 1))),
        });
        let mut changes = 0;
        for start in [
            0x5000_1000,
            0x5000_1000,
            0x7000_1000,
            0x9000_1000,
            0x5000_2000,
        ] {
            let before = (tables.used(), DONE.get().0);
            tables.permit(start, 1, Use::Open).unwrap();
            assert!(tables.usable(start, PAGE, Need::Open));
            assert_eq!(
                tables.used().checked_sub(before.0),
                DONE.get().0.checked_sub(before.1)
            );
            changes += 1;
            assert_eq!(DONE.get().1, changes);
        }
        assert_eq!(DONE.get().0, 4);
        // Each of these takes a table until none is left. The refused one ends in a flush too.
        let mut starts = (0_u64..).map(|n| 0x8000_1000 + (n << 21));
        while tables.divide(starts.next().unwrap(), 1).is_ok() {
            changes += 1;
        }
        assert_eq!((tables.used(), DONE.get().1), (TABLES, changes + 1));
    }

    /// Addresses that are not those of pages close the tables.
    #[test]
    fn odd_parts_of_the_firmware_are_refused() {
        let mut words = Box::new(Words::EMPTY);
        let mut firmware = Firmware {
            code: 0x1000,
            constants: 0x2000,
            data: 0x3000,
            guard: 0x4000,
            stack: 0x5000,
            end: 0x6000,
        };
        assert!(
            Tables::at(&mut words, 0x3000, &firmware)
                .ram(0, 0x1_0000)
                .is_ok()
        );
        firmware.guard = 0x4001;
        let refused = Tables::at(&mut words, 0x3000, &firmware).ram(0, 0x1_0000);
        assert_eq!(refused, Err(Refusal::Order));
    }
}
