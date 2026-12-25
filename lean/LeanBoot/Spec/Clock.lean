-- SPDX-License-Identifier: MIT
import LeanBoot.Promises

/-!
# The clock: what the core must answer

The clock counts the seconds since the start of 1970 in 32 bits. Programs see a date in the Gregorian
calendar (UEFI 2.11, section 8.3). `seconds` says which moment a valid date is, and the date of a
moment is the valid date that is this moment. There is just one, which `LeanBoot.Refinement.Clock`
proves.
-/

namespace LeanBoot.Spec.Clock

/-- A date and a time of day. -/
structure Date where
  /-- The year. -/
  year : Nat
  /-- The month, from 1. -/
  month : Nat
  /-- The day of the month, from 1. -/
  day : Nat
  /-- The hour. -/
  hour : Nat
  /-- The minute. -/
  minute : Nat
  /-- The second. -/
  second : Nat
  deriving DecidableEq, Repr

/-- Whether a year has 366 days. -/
def leap (year : Nat) : Bool := year % 4 = 0 ∧ (year % 100 ≠ 0 ∨ year % 400 = 0)

/-- How many days a year has. -/
def yearDays (year : Nat) : Nat := if leap year then 366 else 365

/-- How many days a month has. -/
def monthDays (year month : Nat) : Nat :=
  if month = 2 then if leap year then 29 else 28
  else if month = 4 ∨ month = 6 ∨ month = 9 ∨ month = 11 then 30
  else 31

/-- The days from the start of 1970 to that of a later year. -/
def daysToYear (year : Nat) : Nat := ((List.range (year - 1970)).map fun i => yearDays (1970 + i)).sum

/-- The days from the start of a year to that of a month. -/
def daysToMonth (year month : Nat) : Nat := ((List.range (month - 1)).map fun i => monthDays year (1 + i)).sum

/-- Whether a date exists and is not before 1970. -/
def Date.valid (d : Date) : Bool :=
  1970 ≤ d.year ∧ 1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ monthDays d.year d.month ∧
    d.hour < 24 ∧ d.minute < 60 ∧ d.second < 60

/-- The days from the start of 1970 to that of a day. -/
def Date.days (d : Date) : Nat := daysToYear d.year + daysToMonth d.year d.month + (d.day - 1)

/-- The seconds from the start of 1970 to a moment. -/
def Date.seconds (d : Date) : Nat := d.days * 86400 + d.hour * 3600 + d.minute * 60 + d.second

/-- The number that the clock is set to for a date, if it can count so far. -/
def count (d : Date) : Option Nat := if d.valid ∧ d.seconds < 2 ^ 32 then some d.seconds else none

/-- Counts whole years or months off some days, from number `from_` on: which one the day is in, and
how many days are left. -/
def off (length : Nat → Nat) : (most from_ days : Nat) → Nat × Nat
  | 0, from_, days => (from_, days)
  | most + 1, from_, days =>
    if days < length from_ then (from_, days) else off length most (from_ + 1) (days - length from_)

/-- The date of a moment that the clock can count to. -/
def date (seconds : Nat) : Date :=
  let days := seconds / 86400
  let (year, rest) := off yearDays 137 1970 days
  let (month, rest) := off (monthDays year) 11 1 rest
  let left := seconds % 86400
  ⟨year, month, rest + 1, left / 3600, left / 60 % 60, left % 60⟩

end LeanBoot.Spec.Clock
