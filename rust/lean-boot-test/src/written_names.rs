// SPDX-License-Identifier: MIT
//! The reader of directories written directly in Rust. It exists only to be compared with the
//! proved one, in answers and in instructions; nothing else may use it.

use lean_boot_names::{LONGEST, Wanted};

use crate::names::{Numbered, Reads};

/// The last entry that was found.
pub(crate) struct Written {
    numbers: Numbered,
    long: [u16; LONGEST],
    long_length: usize,
    short: [u16; 12],
    short_length: usize,
}

type Slot = [u8; 32];

fn half(slot: &Slot, at: usize) -> u64 {
    let bytes = slot.get(at..).and_then(<[u8]>::first_chunk);
    u16::from_le_bytes(bytes.copied().unwrap_or_default()).into()
}

fn word(slot: &Slot, at: usize) -> u64 {
    half(slot, at) | half(slot, at.saturating_add(2)) << 16
}

/// The bytes without the spaces at the end.
fn trimmed(bytes: &[u8]) -> &[u8] {
    let spaces = bytes.iter().rev().take_while(|b| **b == b' ').count();
    bytes
        .get(..bytes.len().saturating_sub(spaces))
        .unwrap_or_default()
}

fn checksum(slot: &Slot) -> u8 {
    let name = slot.iter().take(11);
    name.fold(0, |sum: u8, byte| sum.rotate_right(1).wrapping_add(*byte))
}

const fn fold(unit: u16) -> u16 {
    match unit {
        65..=90 | 192..=214 | 216..=222 => unit.wrapping_add(32),
        _ => unit,
    }
}

impl Written {
    /// Reads the long name that these slots end with.
    fn read_long(&mut self, before: &[Slot], sum: u8) {
        self.long_length = 0;
        let mut length: usize = 0;
        let mut ended = false;
        let mut units = [0; 260];
        for (slot, order) in before.iter().rev().zip(1..=20) {
            let [first, .., _, _] = *slot;
            let mark = first & !64;
            let part = slot[11] & 63 == 15 && slot[13] == sum && first & 128 == 0;
            // The two marks are the number and the number with 64 added.
            if !part || mark != order {
                return;
            }
            let places = (1..11).chain(14..26).chain(28..32).step_by(1);
            for at in places.filter(|at| (*at < 11) == (at & 1 == 1)) {
                let unit = u16::try_from(half(slot, at)).unwrap_or(0);
                ended |= unit == 0;
                if !ended {
                    if let Some(to) = units.get_mut(length) {
                        *to = unit;
                    }
                    length = length.saturating_add(1);
                }
            }
            if first & 64 != 0 {
                if length <= LONGEST {
                    self.long_length = length;
                    for (to, from) in self.long.iter_mut().zip(units) {
                        *to = from;
                    }
                }
                return;
            }
        }
    }

    /// Reads the short name.
    fn read_short(&mut self, slot: &Slot, wanted: Wanted) {
        let case = slot[12];
        let label = wanted == Wanted::Label;
        let (name, end) = slot.split_at(if label { 11 } else { 8 });
        let end = if label {
            &[]
        } else {
            trimmed(end.get(..3).unwrap_or_default())
        };
        let lower = |small: bool| {
            move |byte: &u8| {
                let byte = if small {
                    byte.to_ascii_lowercase()
                } else {
                    *byte
                };
                u16::from(byte)
            }
        };
        let dot = if end.is_empty() { &[][..] } else { b"." };
        let name = trimmed(name).iter().map(lower(case & 8 != 0));
        let end = end.iter().map(lower(case & 16 != 0));
        self.short_length = 0;
        let units = name.chain(dot.iter().map(lower(false))).chain(end);
        for (to, from) in self.short.iter_mut().zip(units) {
            *to = from;
            self.short_length = self.short_length.saturating_add(1);
        }
        if let (5, [first, ..]) = (slot[0], &mut self.short)
            && self.short_length != 0
        {
            *first = 0xe5;
        }
    }
}

impl Reads for Written {
    fn new() -> Self {
        Self {
            numbers: [0; 7],
            long: [0; LONGEST],
            long_length: 0,
            short: [0; 12],
            short_length: 0,
        }
    }

    fn next(&mut self, directory: &[u8], wide: bool, wanted: Wanted, slot: u64) -> bool {
        let (slots, _) = directory.as_chunks::<32>();
        let start = usize::try_from(slot).unwrap_or(usize::MAX);
        for (i, slot) in slots.iter().enumerate().skip(start) {
            let attributes = slot[11];
            if slot[0] == 0 {
                return false;
            }
            let label = attributes & 8 != 0;
            if slot[0] == 0xe5 || attributes & 63 == 15 || label != (wanted == Wanted::Label) {
                continue;
            }
            let high = if wide { half(slot, 20) } else { 0 };
            self.numbers = [
                i as u64,
                attributes.into(),
                high << 16 | half(slot, 26),
                word(slot, 28),
                word(slot, 14),
                word(slot, 22),
                half(slot, 18),
            ];
            self.read_long(slots.get(..i).unwrap_or_default(), checksum(slot));
            self.read_short(slot, wanted);
            return true;
        }
        false
    }

    fn numbers(&self) -> Numbered {
        self.numbers
    }

    fn long(&self) -> impl Iterator<Item = u16> {
        self.long.iter().take(self.long_length).copied()
    }

    fn short(&self) -> impl Iterator<Item = u16> {
        self.short.iter().take(self.short_length).copied()
    }

    fn is(&mut self, name: &[u16]) -> bool {
        let name = || name.iter().copied().map(fold);
        !name().eq([]) && (name().eq(self.long().map(fold)) || name().eq(self.short().map(fold)))
    }
}
