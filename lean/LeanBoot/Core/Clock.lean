-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Memory

/-!
# The clock: the code that runs

Words 1 to 6 hold a date: year, month, day, hour, minute and second. Word 0 holds the seconds since
1970, or 2^32 if there are none for a date. Words 7 and 8 are used while it works.
-/

namespace LeanBoot.Core.Clock

variable {w : UInt64}

open Mem (word put)

/-- How many days a year has. -/
@[inline] def yearDays (year : UInt64) : UInt64 :=
  if year % 4 = 0 && (year % 100 != 0 || year % 400 == 0) then 366 else 365

/-- How many days a month has. -/
@[inline] def monthDays (year month : UInt64) : UInt64 :=
  if month = 2 then yearDays year - 337
  else if month = 4 ∨ month = 6 ∨ month = 9 ∨ month = 11 then 30
  else 31

/-- Counts whole years or months off the days in word 7. What is left stays there, and word 8 holds
the number of the year or month. -/
@[inline] def off (length : UInt64 → UInt64) (most from_ : UInt64) (m : Mem w) : Mem w :=
  loop most from_ (put m 8 from_) fun x m =>
    if word m 7 < length x then .stop m
    else
      let left := word m 7 - length x
      .again (x + 1) (put (put m 7 left) 8 (x + 1))

/-- Counts whole years. -/
def offYears (m : Mem w) : Mem w := off yearDays 137 1970 m

/-- Counts whole months of a year. -/
def offMonths (year : UInt64) (m : Mem w) : Mem w := off (monthDays year) 11 1 m

/-- Writes the date of some seconds. -/
def date (seconds : UInt64) (m : Mem w) : Mem w :=
  let m := offYears (put m 7 (seconds / 86400))
  let year := word m 8
  let m := offMonths year m
  let month := word m 8
  let day := word m 7 + 1
  let left := seconds % 86400
  put (put (put (put (put (put m 1 year) 2 month) 3 day) 4 (left / 3600)) 5 (left / 60 % 60)) 6
    (left % 60)

/-- Adds the days of some years or months to word 7, from number `from_` on. -/
@[inline] def on (length : UInt64 → UInt64) (most from_ : UInt64) (m : Mem w) : Mem w :=
  loop most from_ m fun x m =>
    let days := word m 7 + length x
    .again (x + 1) (put m 7 days)

/-- Adds the days before a year. -/
def onYears (year : UInt64) (m : Mem w) : Mem w := on yearDays (year - 1970) 1970 m

/-- Adds the days of a year before a month. -/
def onMonths (year month : UInt64) (m : Mem w) : Mem w := on (monthDays year) (month - 1) 1 m

/-- Whether the date in the words exists, and the clock may count so far. -/
def valid (m : @& Mem w) : Bool :=
  1970 ≤ word m 1 && word m 1 ≤ 2106 && 1 ≤ word m 2 && word m 2 ≤ 12 && 1 ≤ word m 3 &&
    word m 3 ≤ monthDays (word m 1) (word m 2) && word m 4 < 24 && word m 5 < 60 && word m 6 < 60

/-- Writes the seconds of a date. -/
def count (m : Mem w) : Mem w :=
  if valid m then
    let m := onMonths (word m 1) (word m 2) (onYears (word m 1) (put m 7 0))
    let days := word m 7 + (word m 3 - 1)
    let seconds := days * 86400 + word m 4 * 3600 + word m 5 * 60 + word m 6
    put m 0 (if seconds < 4294967296 then seconds else 4294967296)
  else put m 0 4294967296

/-- The date of what the clock says, whose higher bits do not count. -/
@[export lean_boot_clock_date]
def dateCall (w seconds : UInt64) (m : Mem w) : Mem w := date (seconds % 4294967296) m

/-- What to set the clock to for the date in the words. -/
@[export lean_boot_clock_count]
def countCall (w : UInt64) (m : Mem w) : Mem w := count m

end LeanBoot.Core.Clock
