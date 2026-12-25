// SPDX-License-Identifier: MIT
//! Dates, and the seconds that a clock counts.
//!
//! The answers come from Lean code, `LeanBoot.Core.Clock`, that `build.rs` compiles and links.
//! It is proved to do what `LeanBoot.Spec.Clock` says: every number of seconds has one date that
//! exists, and that date gives the same number.

#![no_std]
#![allow(unsafe_code)]

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The words that the core works in.
const WORDS: usize = 32;

/// A date and a time of day.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Date {
    /// The year.
    pub year: u64,
    /// The month, from 1.
    pub month: u64,
    /// The day of the month, from 1.
    pub day: u64,
    /// The hour.
    pub hour: u64,
    /// The minute.
    pub minute: u64,
    /// The second.
    pub second: u64,
}

/// The date of a moment, in seconds since the start of 1970.
#[must_use]
pub fn date(seconds: u32) -> Date {
    let mut words = [0; WORDS];
    // SAFETY: the core touches only the 32 words, which is proved in Lean, and keeps no pointer.
    unsafe { linked::lean_boot_clock_date(WORDS as u64, seconds.into(), words.as_mut_ptr()) };
    let [_, year, month, day, hour, minute, second, ..] = words;
    Date {
        year,
        month,
        day,
        hour,
        minute,
        second,
    }
}

/// The seconds from the start of 1970 to a date, if it exists and they fit.
#[must_use]
pub fn seconds(date: &Date) -> Option<u32> {
    let mut words = [0; WORDS];
    let [_, year, month, day, hour, minute, second, ..] = &mut words;
    *year = date.year;
    *month = date.month;
    *day = date.day;
    *hour = date.hour;
    *minute = date.minute;
    *second = date.second;
    // SAFETY: the core touches only the 32 words, which is proved in Lean, and keeps no pointer.
    unsafe { linked::lean_boot_clock_count(WORDS as u64, words.as_mut_ptr()) };
    let [seconds, ..] = words;
    u32::try_from(seconds).ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_dates() {
        let date_of = |year, month, day, hour, minute, second| Date {
            year,
            month,
            day,
            hour,
            minute,
            second,
        };
        for (seconds_, date_) in [
            (0, date_of(1970, 1, 1, 0, 0, 0)),
            (951_782_400, date_of(2000, 2, 29, 0, 0, 0)),
            (1_767_225_599, date_of(2025, 12, 31, 23, 59, 59)),
            (u32::MAX, date_of(2106, 2, 7, 6, 28, 15)),
        ] {
            assert_eq!(date(seconds_), date_);
            assert_eq!(seconds(&date_), Some(seconds_));
        }
        assert_eq!(seconds(&date_of(2106, 2, 7, 6, 28, 16)), None);
        assert_eq!(seconds(&date_of(2025, 2, 29, 0, 0, 0)), None);
    }
}
