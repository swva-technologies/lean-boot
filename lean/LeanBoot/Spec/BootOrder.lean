-- SPDX-License-Identifier: MIT
import LeanBoot.Promises.Spec

/-!
# What to boot: what the core must answer

The boot manager works from two variables, `BootNext` and `BootOrder`, and from how many disks could
hold the fallback program (UEFI 2.11, sections 3.1 and 3.5). It reads both once, before it tries
anything. `BootNext` counts if it has the two bytes of a number, and an odd byte at the end of
`BootOrder` does not count.
-/

namespace LeanBoot.Spec.BootOrder

open LeanBoot.BootOrder

/-- The most disks that a number of the answer has room for. The firmware has far fewer. -/
def mostDisks : Nat := 2 ^ 32

/-- What two variables and a number of disks mean. -/
def settings (next order : Bytes) (disks : Nat) : Settings where
  next := if next.size = 2 then some (next.little 0 2) else none
  order := (List.range (order.size / 2)).map fun i => order.little (2 * i) 2
  disks := min disks mostDisks

/-- What to try after `i` things failed: thing `i` of the list, or nothing after its end. -/
def attempt (next order : Bytes) (disks i : Nat) : Option Attempt := (settings next order disks).attempts[i]?

/-- What the boot manager does: it tries one thing after the other until one starts a program that
does not return, or until nothing is left. `at_` says what to try, and `most` is a number of turns
that is large enough. -/
def walk (at_ : Nat → Option Attempt) (boots : Nat → Bool) : (most i : Nat) → List Attempt × Ending
  | 0, _ => ([], .nothingBoots)
  | most + 1, i => match at_ i with
    | none => ([], .nothingBoots)
    | some a =>
      if boots i then ([a], .booted a)
      else
        let r := walk at_ boots most (i + 1)
        (a :: r.1, r.2)

end LeanBoot.Spec.BootOrder
