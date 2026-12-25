-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.DeviceTree

/-!
# Calls: what a caller hands over
-/

namespace LeanBoot.Core

/-- How much memory a caller hands over to a core that reads. -/
structure Sizes where
  /-- The bytes to read. -/
  bytes : UInt64
  /-- The words for the answer. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat

/-- The words as the caller left them: anything at all. -/
def Sizes.mem (s : Sizes) (earlier : Nat → UInt64) : Mem s.words :=
  ⟨Array.ofFn fun i : Fin s.words.toNat => earlier i, by simp, s.enough, 0⟩

theorem Sizes.mem_read (s : Sizes) (earlier : Nat → UInt64) {j : Nat} (h : j < 32) :
    (s.mem earlier).read j = earlier j := by
  have := s.enough
  have h' : j < s.words.toNat := by omega
  simp [Sizes.mem, Mem.read, Array.getD, h']

/-- The rounds that were counted. It has a name of its own so that Lean's kernel, when it compares
two of these, does not work out the memory. -/
def spent {w : UInt64} (m : Mem w) : Nat := m.rounds

theorem spent_eq {w : UInt64} (m : Mem w) : m.rounds = spent m := rfl

theorem after_eq {n w : UInt64} (t : Input n) (m : Mem w) : Mem.after t m = m := rfl

end LeanBoot.Core
