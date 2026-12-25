// SPDX-License-Identifier: MIT
//! Replays the vectors that `MappingVectors.lean` prints: the lives of page tables, with the
//! specification's answer to each call and how some pages may be used after it.
//!
//! How a page may be used is read from the entries, as the processor reads them.

use lean_boot_mapping::{Firmware, Need, PAGE, Refusal, TABLES, Tables, Use, Words};

use crate::replay::{Failure, Numbers};

/// The vectors, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/mapping.vectors"));
/// The fewest answers that must be compared.
const FEWEST: usize = 10_000;
/// Entries in a table.
pub(crate) const ENTRIES: usize = 512;
/// The bytes before the root.
pub(crate) const BEFORE: u64 = 12_288;

/// What page tables need to live in: words for the linked ones, tables for those in Rust.
pub(crate) struct Space {
    /// Words that hold what the life before left there.
    pub(crate) words: Words,
    /// Tables that do.
    pub(crate) tables: [[u64; ENTRIES]; TABLES],
}

impl Space {
    /// What it holds must not matter.
    pub(crate) const fn new() -> Self {
        Self {
            words: Words::EMPTY,
            tables: [[0x5a5a_5a5a_5a5a_5a5a; _]; _],
        }
    }
}

/// The calls on page tables.
pub(crate) trait Calls {
    /// There is RAM here.
    fn ram(&mut self, start: u64, length: u64) -> Result<(), Refusal>;
    /// Nobody may map this.
    fn hide(&mut self, start: u64, length: u64) -> Result<(), Refusal>;
    /// Gives the firmware its rights.
    fn place(&mut self, start: u64, length: u64) -> Result<(), Refusal>;
    /// Maps registers.
    fn device(&mut self, a: u64, n: u64, least: u64, align: u64) -> Result<(), Refusal>;
    /// Whether registers can be mapped.
    fn apart(&mut self, a: u64, n: u64, least: u64, align: u64) -> bool;
    /// Makes room for a later change.
    fn divide(&mut self, start: u64, pages: u64) -> Result<(), Refusal>;
    /// Gives pages a use.
    fn permit(&mut self, start: u64, pages: u64, purpose: Use) -> Result<(), Refusal>;
    /// Whether a range can be used in some way.
    fn usable(&mut self, start: u64, length: u64, need: Need) -> bool;
    /// The tables, and the address of the first.
    fn entries(&self) -> (&[u64], u64);
    /// How many are used.
    fn used(&self) -> usize;
}

/// Page tables to replay.
pub(crate) trait Maps {
    /// Their calls.
    type Tables<'s>: Calls;
    /// Nothing is mapped yet. The words are at an address of which only the number matters.
    fn start<'s>(space: &'s mut Space, base: u64, firmware: &Firmware) -> Self::Tables<'s>;
}

/// The linked page tables.
pub(crate) struct Linked;

impl Maps for Linked {
    type Tables<'s> = Tables<'s>;
    fn start<'s>(space: &'s mut Space, base: u64, firmware: &Firmware) -> Tables<'s> {
        Tables::at(&mut space.words, base, firmware)
    }
}

impl Calls for Tables<'_> {
    fn ram(&mut self, start: u64, length: u64) -> Result<(), Refusal> {
        Self::ram(self, start, length)
    }
    fn hide(&mut self, start: u64, length: u64) -> Result<(), Refusal> {
        Self::hide(self, start, length)
    }
    fn place(&mut self, start: u64, length: u64) -> Result<(), Refusal> {
        Self::place(self, start, length)
    }
    fn device(&mut self, a: u64, n: u64, least: u64, align: u64) -> Result<(), Refusal> {
        Self::device(self, a, n, least, align)
    }
    fn apart(&mut self, a: u64, n: u64, least: u64, align: u64) -> bool {
        Self::apart(self, a, n, least, align)
    }
    fn divide(&mut self, start: u64, pages: u64) -> Result<(), Refusal> {
        Self::divide(self, start, pages)
    }
    fn permit(&mut self, start: u64, pages: u64, purpose: Use) -> Result<(), Refusal> {
        Self::permit(self, start, pages, purpose)
    }
    fn usable(&mut self, start: u64, length: u64, need: Need) -> bool {
        Self::usable(self, start, length, need)
    }
    fn entries(&self) -> (&[u64], u64) {
        (Self::entries(self), self.root())
    }
    fn used(&self) -> usize {
        Self::used(self)
    }
}

/// The bits of an entry that hold an address.
const ADDRESS: u64 = (1 << 48) - PAGE;

/// The number of the use that the entries give a page, or a number of no use if an entry is
/// none that should be there, or maps another address. This is the walk of the Arm architecture
/// manual, D8.2, written apart from every core.
fn walk((entries, root): (&[u64], u64), page: u64) -> Option<u64> {
    const WRONG: u64 = 99;
    let mut table = root;
    for shift in [18_u32, 9, 0] {
        let index = page.checked_shr(shift)? & 0x1ff;
        let at = table
            .checked_sub(root)?
            .checked_div(8)?
            .checked_add(index)?;
        let entry = *entries.get(usize::try_from(at).ok()?)?;
        if entry & 1 == 0 {
            return Some(if entry == 0 { 0 } else { WRONG });
        }
        if entry & 2 != 0 && shift != 0 {
            table = entry & ADDRESS;
            if entry != table | 3 {
                return Some(WRONG);
            }
            continue;
        }
        let first = page.checked_shr(shift)?.checked_shl(shift)?;
        let last_level = entry & 2 != 0;
        if entry & ADDRESS != first.checked_mul(PAGE)? || last_level != (shift == 0) {
            return Some(WRONG);
        }
        // Execute-never at EL0 and EL1 are bits 54 and 53. Then come used, shared, read-only
        // and the memory type.
        return Some(match entry & !ADDRESS & !2 {
            0x0040_0000_0000_0701 => 1,
            0x0040_0000_0000_0781 => 2,
            0x0060_0000_0000_0781 => 3,
            0x0060_0000_0000_0701 => 4,
            0x0060_0000_0000_0705 => 5,
            _ => WRONG,
        });
    }
    None
}

/// The number of a refusal.
const fn status(answer: Result<(), Refusal>) -> u64 {
    match answer {
        Ok(()) => 0,
        Err(Refusal::Order) => 1,
        Err(Refusal::Range) => 2,
        Err(Refusal::Full) => 3,
        Err(Refusal::Unfit) => 4,
        Err(Refusal::InRam) => 5,
        Err(Refusal::Firmware) => 6,
        Err(Refusal::Tree) => 7,
    }
}

/// Compares the answers of page tables with the specification's. Returns how many agreed.
pub(crate) fn replay<M: Maps>(space: &mut Space) -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let mut agreed = 0;
    if vectors.next::<usize>()? != TABLES {
        return Err(Failure::Malformed);
    }
    loop {
        match vectors.next::<u64>()? {
            0 => live::<M>(&mut vectors, &mut agreed, space)?,
            10 => break,
            _ => return Err(Failure::Malformed),
        }
    }
    if agreed < FEWEST || vectors.any_left() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}

/// Replays one life.
fn live<M: Maps>(
    vectors: &mut Numbers,
    agreed: &mut usize,
    space: &mut Space,
) -> Result<(), Failure> {
    let base = vectors.next()?;
    let mut page = || vectors.next::<u64>().map(|page| page.saturating_mul(PAGE));
    let firmware = Firmware {
        code: page()?,
        constants: page()?,
        data: page()?,
        guard: page()?,
        stack: page()?,
        end: page()?,
    };
    let mut tables = M::start(space, base, &firmware);
    loop {
        let call = vectors.next::<u64>()?;
        if call == 9 {
            return Ok(());
        }
        let (start, length) = (vectors.next()?, vectors.next()?);
        let asked = |yes| if yes { 0 } else { 8 };
        let answer = match call {
            1 => status(tables.ram(start, length)),
            2 => status(tables.hide(start, length)),
            3 => status(tables.place(start, length)),
            4 => status(tables.device(start, length, vectors.next()?, vectors.next()?)),
            5 => status(tables.divide(start, length)),
            6 => {
                let purpose = match vectors.next::<u64>()? {
                    1 => Use::Open,
                    2 => Use::Code,
                    3 => Use::Constants,
                    4 => Use::Data,
                    _ => return Err(Failure::Malformed),
                };
                status(tables.permit(start, length, purpose))
            }
            7 => asked(tables.apart(start, length, vectors.next()?, vectors.next()?)),
            8 => {
                let need = match vectors.next::<u64>()? {
                    0 => Need::Read,
                    1 => Need::Write,
                    2 => Need::Execute,
                    3 => Need::Data,
                    4 => Need::Open,
                    5 => Need::Device,
                    _ => return Err(Failure::Malformed),
                };
                asked(tables.usable(start, length, need))
            }
            _ => return Err(Failure::Malformed),
        };
        let mut same = answer == vectors.next::<u64>()?;
        same &= tables.used() == vectors.next::<usize>()?;
        for _ in 0..5 {
            let page = vectors.next()?;
            same &= walk(tables.entries(), page) == Some(vectors.next()?);
        }
        if !same {
            return Err(Failure::Differs(*agreed));
        }
        *agreed = agreed.saturating_add(1);
    }
}
