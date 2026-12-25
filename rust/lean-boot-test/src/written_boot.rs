// SPDX-License-Identifier: MIT
//! The choice of what to boot, the reader of load options and the calendar, written directly in
//! Rust. They exist only to be compared with the proved ones, in answers and in instructions;
//! nothing else may use them.

use lean_boot_clock::Date;
use lean_boot_option::{LoadOption, Refusal};
use lean_boot_order::Attempt;

use crate::boot::Answers;

/// Those written in Rust.
pub(crate) struct Written;

/// The number of two bytes at a place.
fn half(bytes: &[u8], at: usize) -> Option<u16> {
    let bytes = bytes.get(at..)?.first_chunk()?;
    Some(u16::from_le_bytes(*bytes))
}

/// How long the first path of a list is.
fn first_path(list: &[u8]) -> Option<usize> {
    let mut at: usize = 0;
    loop {
        let size = usize::from(half(list, at.checked_add(2)?)?);
        let end = at.checked_add(size)?;
        if size < 4 || end > list.len() {
            return None;
        }
        if half(list, at)? == 0xff7f {
            return (size == 4).then_some(end);
        }
        at = end;
    }
}

/// The parts of an option, if it is not damaged, and its attributes.
fn parts(option: &[u8]) -> Option<(u32, LoadOption<'_>)> {
    let attributes = u32::from_le_bytes(*option.first_chunk()?);
    let length = usize::from(half(option, 4)?);
    let (units, _) = option.get(6..)?.as_chunks::<2>();
    let units = units.iter().position(|unit| *unit == [0, 0])?;
    let start = units.checked_mul(2)?.checked_add(8)?;
    let (list, data) = option.get(start..)?.split_at_checked(length)?;
    let path = list.get(..first_path(list)?)?;
    Some((attributes, LoadOption { path, data }))
}

const fn leap(year: u64) -> bool {
    year.is_multiple_of(4) && (!year.is_multiple_of(100) || year.is_multiple_of(400))
}

/// How many days a month has.
const fn month_days(year: u64, month: u64) -> u64 {
    match month {
        2 if leap(year) => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

const fn year_days(year: u64) -> u64 {
    if leap(year) { 366 } else { 365 }
}

impl Answers for Written {
    fn attempt(next: &[u8], order: &[u8], disks: u64, failed: u64) -> Option<Attempt> {
        let mut failed = failed;
        if let [low, high] = next {
            match failed.checked_sub(1) {
                None => return Some(Attempt::Option(u16::from_le_bytes([*low, *high]))),
                Some(rest) => failed = rest,
            }
        }
        let (order, _) = order.as_chunks::<2>();
        match failed.checked_sub(order.len() as u64) {
            None => {
                let number = order.get(usize::try_from(failed).ok()?)?;
                Some(Attempt::Option(u16::from_le_bytes(*number)))
            }
            Some(disk) => (disk < disks).then_some(Attempt::Fallback(disk)),
        }
    }

    fn read(option: &[u8]) -> Result<LoadOption<'_>, Refusal> {
        let (attributes, read) = parts(option).ok_or(Refusal::Damaged)?;
        if attributes & 0x1f01 == 1 {
            Ok(read)
        } else {
            Err(Refusal::Off)
        }
    }

    fn date(seconds: u32) -> Date {
        let seconds = u64::from(seconds);
        let mut days = seconds / 86_400;
        let (mut year, mut month) = (1970, 1);
        while let Some(rest) = days.checked_sub(year_days(year)) {
            days = rest;
            year = year.wrapping_add(1);
        }
        while let Some(rest) = days.checked_sub(month_days(year, month)) {
            days = rest;
            month = month.wrapping_add(1);
        }
        Date {
            year,
            month,
            day: days.wrapping_add(1),
            hour: seconds / 3600 % 24,
            minute: seconds / 60 % 60,
            second: seconds % 60,
        }
    }

    fn seconds(date: &Date) -> Option<u32> {
        let Date {
            year,
            month,
            day,
            hour,
            minute,
            second,
        } = *date;
        // A later year is too far for the clock.
        let valid = (1970..2107).contains(&year)
            && (1..=12).contains(&month)
            && (1..=month_days(year, month)).contains(&day)
            && hour < 24
            && minute < 60
            && second < 60;
        if !valid {
            return None;
        }
        let years = (1970..year).map(year_days).fold(0, u64::wrapping_add);
        let months = (1..month).map(|m| month_days(year, m));
        let days = months.fold(years, u64::wrapping_add).wrapping_add(day);
        let hours = days.wrapping_sub(1).wrapping_mul(24).wrapping_add(hour);
        let minutes = hours.wrapping_mul(60).wrapping_add(minute);
        u32::try_from(minutes.wrapping_mul(60).wrapping_add(second)).ok()
    }
}
