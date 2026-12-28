-- SPDX-License-Identifier: MIT
import LeanBoot.Devices.Impl
import LeanBoot.Devices.Spec
import LeanBoot.Promises.Spec

/-!
# What devices say: the code that runs answers what the specification says

Every function works on words, so each proof turns conditions and sums on words into those on the
numbers they stand for.
-/

namespace LeanBoot.Core.Devices

open Spec.Devices (State Key Ask)

/-- Turns the conditions of a goal about words into conditions on numbers. -/
macro "numbers" : tactic => `(tactic|
  simp only [ne_eq, ← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
    UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod,
    UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod])

theorem kind_eq (a b c : UInt64) :
    (kind a b c).toNat = Spec.Devices.kind a.toNat b.toNat c.toNat := by
  unfold kind Spec.Devices.kind
  numbers
  split <;> rfl

theorem features_eq (a b : UInt64) :
    (features a b).toNat = Spec.Devices.features a.toNat b.toNat := by
  unfold features Spec.Devices.features Spec.Devices.known
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  numbers
  split
  · rw [UInt64.toNat_and]
    congr 1
    split <;> rfl
  · rfl

theorem blockSize_eq (a b : UInt64) :
    (blockSize a b).toNat = Spec.Devices.blockSize a.toNat b.toNat := by
  unfold blockSize Spec.Devices.blockSize
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
  numbers
  have : a.toNat / 64 % 2 = 0 ↔ ¬ a.toNat / 64 % 2 = 1 := by omega
  simp only [this]
  repeat' split
  all_goals rfl

theorem blocks_eq (a b : UInt64) :
    (blocks a b).toNat = Spec.Devices.blocks a.toNat b.toNat := by
  unfold blocks Spec.Devices.blocks
  numbers
  split
  · numbers
  · rfl

theorem largest_eq (a b c d : UInt64) :
    (largest a b c d).toNat = Spec.Devices.largest a.toNat b.toNat c.toNat d.toNat := by
  unfold largest Spec.Devices.largest
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  generalize hr : (if b / 2 % 2 = 1 ∧ d < c then d else c) = r
  have : (if b.toNat / 2 ^ 1 % 2 = 1 ∧ d.toNat < c.toNat then d.toNat else c.toNat) = r.toNat := by
    rw [← hr]
    numbers
    split <;> rfl
  rw [this]
  numbers
  split
  · rfl
  · have := r.toNat_lt
    have := Nat.div_mul_le_self r.toNat a.toNat
    numbers
    omega

theorem refusal_eq (a b c d : UInt64) :
    (refusal a b c d).toNat = Spec.Devices.refusal a.toNat b.toNat c.toNat d.toNat := by
  unfold refusal Spec.Devices.refusal
  by_cases h : b = 0
  · subst h; simp
  · have h' : ¬ b.toNat = 0 := fun e => h (UInt64.toNat_inj.mp e)
    rw [ite_eq_right h]
    simp only [h', false_or]
    numbers
    split
    · rfl
    · have := a.toNat_lt
      generalize d.toNat / b.toNat = n
      by_cases h : c.toNat + n ≤ a.toNat
      · rw [ite_eq_left h, ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right h, ite_eq_right (by omega)]; rfl

theorem sector_eq (a b c : UInt64) :
    (sector a b c).toNat = Spec.Devices.sector a.toNat b.toNat c.toNat := by
  unfold sector Spec.Devices.sector
  numbers
  omega

theorem piece_eq (a b : UInt64) :
    (piece a b).toNat = Spec.Devices.piece a.toNat b.toNat := by
  unfold piece Spec.Devices.piece
  numbers
  split <;> omega

theorem whole_eq (a b c : UInt64) :
    (whole a b c).toNat = Spec.Devices.whole a.toNat b.toNat c.toNat := by
  unfold whole Spec.Devices.whole
  numbers
  split <;> rfl

theorem inside_eq (a b c d : UInt64) :
    (inside a b c d).toNat = Spec.Devices.inside a.toNat b.toNat c.toNat d.toNat := by
  unfold inside Spec.Devices.inside
  have := a.toNat_lt
  have := d.toNat_lt
  numbers
  by_cases h : c.toNat ≤ a.toNat ∧ a.toNat + b.toNat ≤ c.toNat + d.toNat
  · rw [ite_eq_left h, ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right h, ite_eq_right (by omega)]; rfl

theorem pageFrom_eq (a : UInt64) : (pageFrom a).toNat = Spec.Devices.pageFrom a.toNat := by
  unfold pageFrom Spec.Devices.pageFrom
  numbers
  split
  · numbers; omega
  · rfl

theorem beside_eq (a b c d : UInt64) :
    (beside a b c d).toNat = Spec.Devices.beside a.toNat b.toNat c.toNat d.toNat := by
  unfold beside Spec.Devices.beside
  have := a.toNat_lt
  have := c.toNat_lt
  have := d.toNat_lt
  numbers
  by_cases h : a.toNat + b.toNat ≤ c.toNat ∨ c.toNat + d.toNat ≤ a.toNat
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    split
    · rw [pageFrom_eq]; numbers; congr 1; omega
    · unfold Spec.Devices.pageFrom; rw [ite_eq_right (by omega)]; rfl

theorem framed_eq (a b : UInt64) :
    (framed a b).toNat = Spec.Devices.framed a.toNat b.toNat := by
  unfold framed Spec.Devices.framed
  numbers
  split <;> rfl

/-! ## Keys -/

theorem scanOfLetter_eq (b : UInt64) :
    (scanOfLetter b).toNat = Spec.Devices.scanOfLetter b.toNat := by
  unfold scanOfLetter Spec.Devices.scanOfLetter
  numbers
  repeat' split
  all_goals first | rfl | (numbers; omega)

theorem scanOfNumber_eq (n : UInt64) :
    (scanOfNumber n).toNat = Spec.Devices.scanOfNumber n.toNat := by
  unfold scanOfNumber Spec.Devices.scanOfNumber
  numbers
  repeat' split
  all_goals first | rfl | (numbers; omega)

theorem scanOfLetter_lt (n : Nat) : Spec.Devices.scanOfLetter n < 32 := by
  unfold Spec.Devices.scanOfLetter
  repeat' split
  all_goals omega

theorem scanOfNumber_lt (n : Nat) : Spec.Devices.scanOfNumber n < 32 := by
  unfold Spec.Devices.scanOfNumber
  repeat' split
  all_goals omega

/-- A state and a key as the number that the specification makes of them. -/
def packed (x : State × Key) : Nat := Spec.Devices.pack x.1 x.2

theorem plain_eq (b : UInt64) : (plain b).toNat = packed (Spec.Devices.plain b.toNat) := by
  unfold plain Spec.Devices.plain
  numbers
  repeat' split
  all_goals first
    | rfl
    | (simp only [packed, Spec.Devices.pack, State.code]; numbers; omega)

theorem last_eq {b scan : UInt64} {s : Nat} (h : scan.toNat = s) (h' : s < 32) :
    (last b scan).toNat = packed (Spec.Devices.last b.toNat s) := by
  unfold last Spec.Devices.last
  numbers
  split
  · exact plain_eq b
  · simp only [packed, Spec.Devices.pack, State.code]; numbers; omega

theorem lastOf_eq {b n : UInt64} {k : Nat} (h : n.toNat = k) :
    (lastOf b n).toNat = packed (Spec.Devices.last b.toNat
      (if b.toNat = 126 then Spec.Devices.scanOfNumber k else Spec.Devices.scanOfLetter b.toNat)) := by
  unfold lastOf
  subst h
  refine last_eq ?_ ?_
  · numbers
    split
    · exact scanOfNumber_eq n
    · exact scanOfLetter_eq b
  · split
    · exact scanOfNumber_lt _
    · exact scanOfLetter_lt _

theorem key_eq (state b : UInt64) :
    (key state b).toNat = packed (Spec.Devices.key (.of state.toNat) b.toNat) := by
  have of : State.of state.toNat = if state.toNat = 1 then .escape
      else if state.toNat = 2 then .bracket else if state.toNat = 3 then .letter
      else if 16 ≤ state.toNat ∧ state.toNat ≤ 115 then .number (state.toNat - 16)
      else if 128 ≤ state.toNat ∧ state.toNat ≤ 227 then .rest (state.toNat - 128)
      else .ground := rfl
  rw [of]
  unfold key
  have small : ∀ s : State, ∀ v : UInt64, v.toNat = s.code → v.toNat = packed (s, .none) :=
    fun s v h => by simp only [packed, Spec.Devices.pack, Key.none]; omega
  simp only [← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  by_cases h1 : state.toNat = 1
  · rw [ite_eq_left h1, ite_eq_left h1]
    unfold Spec.Devices.key
    dsimp only
    repeat' split
    all_goals first | rfl | exact plain_eq b
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h3 : state.toNat = 3
  · rw [ite_eq_left h3, ite_eq_right (by omega), ite_eq_left h3]
    exact last_eq (scanOfLetter_eq b) (scanOfLetter_lt _)
  rw [ite_eq_right h3]
  by_cases h2 : state.toNat = 2
  · rw [ite_eq_left h2, ite_eq_left h2]
    unfold Spec.Devices.key
    dsimp only
    repeat' split
    · refine small _ _ ?_
      numbers; simp only [State.code]; omega
    · rfl
    · exact last_eq (scanOfLetter_eq b) (scanOfLetter_lt _)
  rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h3]
  by_cases h4 : 16 ≤ state.toNat ∧ state.toNat ≤ 115
  · rw [ite_eq_left h4, ite_eq_left h4]
    have e : (state - 16).toNat = state.toNat - 16 := by numbers; omega
    unfold Spec.Devices.key
    dsimp only
    split
    · refine small _ _ ?_
      have n : (10 * (state - 16) + (b - 48)).toNat = 10 * (state.toNat - 16) + (b.toNat - 48) := by
        numbers; omega
      simp only [State.code, Spec.Devices.limit, ← n]
      split <;> (rw [UInt64.toNat_add]; simp only [UInt64.toNat_ofNat, Nat.reducePow]; omega)
    · split
      · refine small _ _ ?_; numbers; simp only [State.code]; omega
      · exact lastOf_eq e
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : 128 ≤ state.toNat ∧ state.toNat ≤ 227
  · rw [ite_eq_left h5, ite_eq_left h5]
    have e : (state - 128).toNat = state.toNat - 128 := by numbers; omega
    unfold Spec.Devices.key
    dsimp only
    split
    · refine small _ _ ?_; simp only [State.code]; omega
    · exact lastOf_eq e
  rw [ite_eq_right h5, ite_eq_right h5]
  exact plain_eq b

theorem quiet_eq (state : UInt64) :
    (quiet state).toNat = Spec.Devices.pack .ground (Spec.Devices.quiet (.of state.toNat)) := by
  unfold quiet Spec.Devices.quiet
  have : State.of state.toNat = .escape ↔ state.toNat = 1 := by
    unfold State.of
    repeat' split
    all_goals simp_all
  simp only [this]
  numbers
  split <;> rfl

/-! ## Beside the specification -/

/-- What the linked call that belongs to a question answers. -/
def run : Ask → UInt64
  | .kind a b c => kind a b c
  | .features a b => features a b
  | .blockSize a b => blockSize a b
  | .blocks a b => blocks a b
  | .largest a b c d => largest a b c d
  | .refusal a b c d => refusal a b c d
  | .sector a b c => sector a b c
  | .piece a b => piece a b
  | .whole a b c => whole a b c
  | .inside a b c d => inside a b c d
  | .pageFrom a => pageFrom a
  | .beside a b c d => beside a b c d
  | .key a b => key a b
  | .quiet a => quiet a
  | .framed a b => framed a b

/-- The linked calls on what devices say. They have no loops. -/
def caller : LeanBoot.Core Unit Ask Nat where
  specification _ ask := ask.answer
  running _ ask := (run ask).toNat
  rounds _ _ := 0
  budget _ := 0

theorem caller_kept : caller.Promise where
  equal _ ask := by
    cases ask with
    | kind => exact kind_eq ..
    | features => exact features_eq ..
    | blockSize => exact blockSize_eq ..
    | blocks => exact blocks_eq ..
    | largest => exact largest_eq ..
    | refusal => exact refusal_eq ..
    | sector => exact sector_eq ..
    | piece => exact piece_eq ..
    | whole => exact whole_eq ..
    | inside => exact inside_eq ..
    | pageFrom => exact pageFrom_eq ..
    | beside => exact beside_eq ..
    | key => exact key_eq ..
    | quiet => exact quiet_eq ..
    | framed => exact framed_eq ..
  bounded _ _ := Nat.le_refl _

end LeanBoot.Core.Devices
