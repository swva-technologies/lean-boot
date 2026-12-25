-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Memory

/-!
# Reading bytes

Every load checks its place against the size of the input, so no proof about where a
core reads is needed to run it. A place outside reads as 0.
-/

namespace LeanBoot.Core

variable {n : UInt64}

/-- The byte at `i`, or 0 outside the input. -/
@[inline] def Input.at (t : @& Input n) (i : UInt64) : UInt64 :=
  if h : i < n then t.get i (UInt64.lt_iff_toNat_lt.mp h) else 0

/-- The big-endian number of 32 bits at `i`, or 0 if it does not end inside the input. -/
@[inline] def Input.cell (t : @& Input n) (i : UInt64) : UInt64 :=
  if h : 4 ≤ n ∧ i ≤ n - 4 then
    have : i.toNat + 4 ≤ n.toNat := by
      simp only [UInt64.le_iff_toNat_le, UInt64.toNat_sub, UInt64.toNat_ofNat] at h
      omega
    have := n.toNat_lt
    t.get i (by omega) * 16777216 + t.get (i + 1) (by simp; omega) * 65536 +
      t.get (i + 2) (by simp; omega) * 256 + t.get (i + 3) (by simp; omega)
  else 0

/-- The little-endian number of 16 bits at `i`. A byte outside the input counts as 0. -/
@[inline] def Input.half (t : @& Input n) (i : UInt64) : UInt64 := t.at i + t.at (i + 1) * 256

/-- The little-endian number of 32 bits at `i`. -/
@[inline] def Input.word (t : @& Input n) (i : UInt64) : UInt64 := t.half i + t.half (i + 2) * 65536

/-- `reads% t p "text"`: the bytes at `p` are the text's and then a zero, compared one
by one and only as far as they agree. -/
syntax "reads% " ident term:max str : term

macro_rules
  | `(reads% $t $p $s) => do
    let bytes := s.getString.toList.map (·.toNat) ++ [0]
    let tests ← bytes.zipIdx.mapM fun (b, i) =>
      `(Input.at $t ($p + $(Lean.quote i)) == $(Lean.quote b))
    tests.foldrM (fun a b => `($a && $(⟨b⟩))) (← `(true))

/-- `begins% t p length "text"`: the `length` bytes at `p` start with the text and a zero. -/
syntax "begins% " ident term:max term:max str : term

/-- `is% t p length "text"`: the `length` bytes at `p` are the text and a zero. -/
syntax "is% " ident term:max term:max str : term

macro_rules
  | `(begins% $t $p $len $s) =>
    `(decide ($(Lean.quote (s.getString.length + 1)) ≤ $len) && reads% $t $p $s)
  | `(is% $t $p $len $s) =>
    `($len == $(Lean.quote (s.getString.length + 1)) && reads% $t $p $s)

end LeanBoot.Core
