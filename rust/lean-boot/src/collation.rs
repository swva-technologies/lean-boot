// SPDX-License-Identifier: MIT
//! `EFI_UNICODE_COLLATION_PROTOCOL` (UEFI 2.11, section 13.12), for English.
//!
//! None of its functions has a status. With a pointer that is wrong, or a string of more than
//! [`MOST`] characters, one that changes something does nothing, and the others answer 0.

use lean_boot::order;
use lean_boot_uefi::files::{COLLATION, Collation};
use lean_boot_uefi::{Address, Status};

use crate::devices::publish;
use crate::pointers::{PART, Reach};
use crate::protocols::{install, protocol};
use crate::services::serve;
use crate::state::State;

/// The most characters of a string.
const MOST: usize = 1024;

/// Makes the protocol, on a handle of its own.
pub(crate) fn make(s: &mut State) -> Result<(), Status> {
    let languages = publish(s, *b"en\0")?;
    let interface = Collation {
        compare,
        matches,
        lower,
        upper,
        from_fat,
        to_fat,
        languages,
    };
    let interface = publish(s, interface)?;
    install(s, None, protocol(COLLATION), interface).map(|_| ())
}

/// A string, without its zero.
struct Text {
    units: [u16; MOST],
    length: usize,
}

impl Text {
    fn read(reach: &Reach, mut at: Address) -> Result<Self, Status> {
        let mut text = Self {
            units: [0; MOST],
            length: 0,
        };
        loop {
            let (part, count) = reach.text(at)?;
            for &unit in part.iter().take(count.min(PART)) {
                if unit == 0 {
                    return Ok(text);
                }
                let place = text.units.get_mut(text.length);
                *place.ok_or(Status::INVALID_PARAMETER)? = unit;
                text.length = text.length.saturating_add(1);
            }
            at = at.saturating_add((count as u64).saturating_mul(2));
        }
    }

    fn get(&self) -> &[u16] {
        self.units.get(..self.length).unwrap_or_default()
    }
}

/// Does the work of a function that answers with a number, or with 0.
fn answer<T: Default>(work: impl FnOnce(&mut State) -> Result<T, Status>) -> T {
    let mut answer = T::default();
    let _ = serve(|s| {
        answer = work(s)?;
        Ok(())
    });
    answer
}

/// `StriColl`.
extern "efiapi" fn compare(_this: Address, first: Address, second: Address) -> i64 {
    answer(|s| {
        let (first, second) = (Text::read(&s.reach, first)?, Text::read(&s.reach, second)?);
        Ok(order::compare(first.get(), second.get()))
    })
}

/// `MetaiMatch`.
extern "efiapi" fn matches(_this: Address, text: Address, pattern: Address) -> u8 {
    answer(|s| {
        let (text, pattern) = (Text::read(&s.reach, text)?, Text::read(&s.reach, pattern)?);
        Ok(order::matches(text.get(), pattern.get()).into())
    })
}

/// Changes every character of a string.
fn change(at: Address, new: impl Fn(u16) -> u16) {
    answer(|s| {
        let text = Text::read(&s.reach, at)?;
        let bytes = (text.length as u64).saturating_mul(2);
        let (places, _) = s.reach.bytes_mut(at, bytes)?.as_chunks_mut::<2>();
        for (place, unit) in places.iter_mut().zip(text.get()) {
            *place = new(*unit).to_le_bytes();
        }
        Ok(())
    });
}

/// `StrLwr`.
extern "efiapi" fn lower(_this: Address, text: Address) {
    change(text, order::lower);
}

/// `StrUpr`.
extern "efiapi" fn upper(_this: Address, text: Address) {
    change(text, order::upper);
}

/// `FatToStr`. The bytes end with a zero, or after so many of them.
extern "efiapi" fn from_fat(_this: Address, size: u64, fat: Address, text: Address) {
    answer(|s| {
        let mut units = [0; MOST];
        let mut length: u64 = 0;
        while length < size {
            let byte: u8 = s.reach.load(fat.saturating_add(length))?;
            if byte == 0 {
                break;
            }
            let place = usize::try_from(length).ok();
            let place = place.and_then(|i| units.get_mut(i));
            *place.ok_or(Status::INVALID_PARAMETER)? = u16::from(byte);
            length = length.saturating_add(1);
        }
        let bytes = length.saturating_add(1).saturating_mul(2);
        let (places, _) = s.reach.bytes_mut(text, bytes)?.as_chunks_mut::<2>();
        // The zero at the end comes from what was not filled.
        let units = units.iter().copied().chain([0]);
        for (place, unit) in places.iter_mut().zip(units) {
            *place = unit.to_le_bytes();
        }
        Ok(())
    });
}

/// `StrToFat`. Says whether a character had to be replaced, so that the name needs a long one too.
/// Spaces and dots are left out, and there is no zero at the end.
extern "efiapi" fn to_fat(_this: Address, text: Address, size: u64, fat: Address) -> u8 {
    answer(|s| {
        const LEFT_OUT: [u16; 2] = [b' ' as u16, b'.' as u16];
        let text = Text::read(&s.reach, text)?;
        let units = text.get().iter().filter(|unit| !LEFT_OUT.contains(unit));
        let count = (units.clone().count() as u64).min(size);
        let mut replaced = false;
        for (place, unit) in s.reach.bytes_mut(fat, count)?.iter_mut().zip(units) {
            let byte = order::to_fat(*unit);
            replaced |= byte.is_none();
            *place = byte.unwrap_or(b'_');
        }
        Ok(replaced.into())
    })
}
