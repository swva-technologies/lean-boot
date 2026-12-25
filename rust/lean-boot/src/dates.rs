// SPDX-License-Identifier: MIT
//! The machine's clock (UEFI 2.11, section 8.3). It counts seconds, and the core of
//! `lean-boot-clock` turns them into dates and back.

use lean_boot::plan::CLOCK_EXTENT;
use lean_boot_clock::Date;
use lean_boot_mapping::Tables;
use lean_boot_tree::{Findings, Kind};
use lean_boot_uefi::Status;
use lean_boot_uefi::files::Time;

use crate::registers::Registers;

/// `RTCDR`: the seconds since the start of 1970.
const COUNT: u32 = 0;
/// `RTCLR`: seconds to go on from.
const LOAD: u32 = 8;
/// `RTCCR`: whether it counts.
const CONTROL: u32 = 12;
const _: () = assert!(CONTROL as u64 + 4 == CLOCK_EXTENT);
/// The most minutes between a zone's time and UTC.
const ZONE: i16 = 1440;

/// The clock, if there is one.
pub(crate) struct Dates {
    registers: Option<Registers>,
    /// What `SetTime` was told of the time zone, which is only given back.
    zone: i16,
    /// The same, of daylight saving time.
    daylight: u8,
}

impl Dates {
    /// The first PL031 that the device tree tells of.
    pub(crate) fn find(tables: &mut Tables<'_>, findings: &Findings<'_>) -> Self {
        let found = findings.of(Kind::Clock).next();
        let registers = found.and_then(|found| Registers::map(tables, &found, CLOCK_EXTENT));
        if let Some(registers) = &registers {
            registers.write(CONTROL, 1);
        }
        Self {
            registers,
            zone: Time::LOCAL,
            daylight: 0,
        }
    }

    /// The time now.
    pub(crate) fn get(&self) -> Option<Time> {
        let date = lean_boot_clock::date(self.registers.as_ref()?.read(COUNT));
        // Each has a value that fits, which is proved.
        let small = |number: u64| u8::try_from(number).ok();
        Some(Time {
            year: u16::try_from(date.year).ok()?,
            month: small(date.month)?,
            day: small(date.day)?,
            hour: small(date.hour)?,
            minute: small(date.minute)?,
            second: small(date.second)?,
            padding: 0,
            nanosecond: 0,
            time_zone: self.zone,
            daylight: self.daylight,
            padding_2: 0,
        })
    }

    /// Sets it.
    pub(crate) fn set(&mut self, time: &Time) -> Result<(), Status> {
        let registers = self.registers.as_ref().ok_or(Status::UNSUPPORTED)?;
        let date = Date {
            year: time.year.into(),
            month: time.month.into(),
            day: time.day.into(),
            hour: time.hour.into(),
            minute: time.minute.into(),
            second: time.second.into(),
        };
        let zone = (-ZONE..=ZONE).contains(&time.time_zone) || time.time_zone == Time::LOCAL;
        if !zone || time.nanosecond >= 1_000_000_000 || time.daylight & !3 != 0 {
            return Err(Status::INVALID_PARAMETER);
        }
        let seconds = lean_boot_clock::seconds(&date).ok_or(Status::INVALID_PARAMETER)?;
        registers.write(LOAD, seconds);
        self.zone = time.time_zone;
        self.daylight = time.daylight;
        Ok(())
    }
}
