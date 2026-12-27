-- SPDX-License-Identifier: MIT
import LeanBoot.MemoryMap.Spec

/-!
# Memory map: calls that no program can make
-/

namespace LeanBoot.Spec.MemoryMap

open LeanBoot.MemoryMap

variable {room : Nat} {s s' : State}

/-! ## The machine -/

/-- A program can name this kind: a number of its own is a 64-bit one, and is not one that
UEFI gave a meaning. -/
def KindFits : Kind → Prop
  | .custom number => 0x70000000 ≤ number ∧ number < 2 ^ 64
  | _ => True

/-- The answer to a call that no program can make. -/
def State.misfit (s : State) : State × Reply :=
  (s, .refused (if s.ended then .ended else .invalidParameter))

end LeanBoot.Spec.MemoryMap
