-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Loader
import LeanBoot.Spec.Loader
import LeanBoot.Memory.Refinement
import LeanBoot.Text.Refinement

/-!
# Program loader: walking the table of relocations

The loop of the core takes the steps of `walk` in the specification.
-/

namespace LeanBoot.Core.Loader

open LeanBoot.Spec.Loader (Cursor Next)
open Mem (word put)
open Rows

variable {n w : UInt64} (t : Input n) {m m' : Mem w}

theorem load_eq (i : UInt64) (h : i.toNat + 4 ≤ 2 ^ 64) :
    (load t i).toNat = t.view.little i.toNat 4 := word_eq t i h

theorem load_lt (i : UInt64) (h : i.toNat + 4 ≤ 2 ^ 64) : (load t i).toNat < 4294967296 := by
  rw [load_eq t i h]; exact little_lt _ 4 _

theorem half_lt (i : UInt64) (h : i.toNat + 2 ≤ 2 ^ 64) : (t.half i).toNat < 65536 := by
  rw [half_eq t i h]; exact little_lt _ 2 _

/-- The place in the table that the words hold. -/
noncomputable def cursor (m : Mem w) : Cursor :=
  ⟨(m.read 6).toNat, (m.read 7).toNat, (m.read 8).toNat, (m.read 9).toNat⟩

/-- A place that opening a file, or a step from such a place, leads to. -/
structure Sane (n : Nat) (c : Cursor) : Prop where
  /-- The block ends after what is read next. -/
  inside : c.at_ ≤ c.stop
  /-- It ends in the table. -/
  block : c.stop ≤ c.last
  /-- Whole entries are left. -/
  even : (c.stop - c.at_) % 2 = 0
  /-- The table is in the file. -/
  fits : c.last ≤ n
  /-- Places are small. -/
  small : c.last < 2 ^ 34
  /-- So are addresses. -/
  page : c.page < 2 ^ 32

/-- What the words show after a look for the next word to relocate. -/
def Shows (m : Mem w) : Next → Prop
  | .word offset c => m.read 0 = 0 ∧ (m.read 13).toNat = offset ∧ cursor m = c
  | .finished => m.read 0 = 1
  | .malformed => m.read 0 = 2

/-- What the caller reads in the words. -/
noncomputable def shown (m : Mem w) : Next :=
  if m.read 0 = 0 then .word (m.read 13).toNat (cursor m)
  else if m.read 0 = 1 then .finished
  else .malformed

theorem Shows.eq {x : Next} (h : Shows m x) : shown m = x := by
  unfold shown
  cases x with
  | word o c => rw [ite_eq_left h.1, h.2.1, h.2.2]
  | finished => simp [show m.read 0 = 1 from h]
  | malformed => simp [show m.read 0 = 2 from h]

/-- A call for the next word. `goes c x` says that the call after it starts from `c`. -/
structure Walked (m m' : Mem w) (file : Bytes) (x : Next) : Prop where
  /-- The answer is there. -/
  shows : Shows m' x
  /-- The size of the program is as it was. -/
  pages : m'.read 1 = m.read 1
  /-- The place is still one to go on from. -/
  sane : Sane file.size (cursor m')
  /-- Once there is no word more, there never is one. -/
  stays : (∀ o c, x ≠ .word o c) → ∀ most,
    Spec.Loader.walk file (m.read 1).toNat (most + 1) (cursor m') = x
  /-- A round for each look. -/
  rounds : m'.rounds ≤ m.rounds + file.size + 1

theorem walk_did (h : Sane n.toNat (cursor m)) (hp : (m.read 1).toNat ≤ 2 ^ 20) :
    Walked m (walk t m) t.view (Spec.Loader.next t.view (m.read 1).toNat (cursor m)) := by
  have view : t.view.size = n.toNat := rfl
  generalize hx : Spec.Loader.next t.view (m.read 1).toNat (cursor m) = answer
  unfold Spec.Loader.next at hx
  have budget : (cursor m).last - (cursor m).at_ + 1 ≤ t.view.size + 1 := by
    have := h.fits; omega
  unfold walk
  refine loop_rule (P := fun left _ m' => Sane n.toNat (cursor m') ∧ m'.read 0 = 2 ∧
      m'.read 1 = m.read 1 ∧ m'.rounds + left ≤ m.rounds + t.view.size + 1 ∧
      0 < left + 1 ∧ (cursor m').last - (cursor m').at_ + 1 ≤ left ∧
      Spec.Loader.walk t.view (m.read 1).toNat left (cursor m') = answer)
    (Q := fun m' => Walked m m' t.view answer) ?_ ?_ ?_
  · rintro left x m' ⟨sane, z, p1, r, -, le, e⟩
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := sane
    have c0 : (m'.read 6).toNat ≤ (m'.read 7).toNat := i1
    have c1 : (m'.read 7).toNat ≤ (m'.read 8).toNat := i2
    have c2 : ((m'.read 7).toNat - (m'.read 6).toNat) % 2 = 0 := i3
    have c3 : (m'.read 8).toNat < 2 ^ 34 := i5
    have c4 : (m'.read 9).toNat < 2 ^ 32 := i6
    have le : (m'.read 8).toNat - (m'.read 6).toNat + 1 ≤ left + 1 := le
    have six : word m'.tick 6 = m'.read 6 := Mem.word_eq ..
    have seven : word m'.tick 7 = m'.read 7 := Mem.word_eq ..
    have eight : word m'.tick 8 = m'.read 8 := Mem.word_eq ..
    have nine : word m'.tick 9 = m'.read 9 := Mem.word_eq ..
    have one : word m'.tick 1 = m.read 1 := (Mem.word_eq ..).trans p1
    dsimp only
    rw [six, seven, eight, nine, one]
    unfold Spec.Loader.walk at e
    have same : (cursor m').at_ = (cursor m').stop ↔ m'.read 6 = m'.read 7 := UInt64.toNat_inj
    have same' : (cursor m').at_ = (cursor m').last ↔ m'.read 6 = m'.read 8 := UInt64.toNat_inj
    simp only [same, same'] at e
    by_cases b : m'.read 6 = m'.read 7
    · rw [ite_eq_left b] at e ⊢
      by_cases l : m'.read 6 = m'.read 8
      · rw [ite_eq_left l] at e ⊢
        subst e
        have cur : cursor (m'.tick.put 0 1) = cursor m' := by simp [cursor]
        refine ⟨by simp [Shows], by simp [p1], cur ▸ ⟨i1, i2, i3, i4, i5, i6⟩, fun _ most => ?_,
          by simp only [Mem.rounds_put, Mem.rounds_tick]; omega⟩
        rw [cur]
        unfold Spec.Loader.walk
        simp only [same, same', b, ite_true]
        rw [ite_eq_left (b ▸ l)]
      · rw [ite_eq_right l] at e ⊢
        have a4 : (m'.read 6 + 4).toNat = (m'.read 6).toNat + 4 := by
          simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
        have s := load_eq t (m'.read 6 + 4) (by omega)
        have sl := load_lt t (m'.read 6 + 4) (by omega)
        have pg := load_eq t (m'.read 6) (by omega)
        have pl := load_lt t (m'.read 6) (by omega)
        rw [a4] at s
        generalize load t (m'.read 6 + 4) = size at s sl
        have sum : (m'.read 6 + size).toNat = (m'.read 6).toNat + size.toNat := by
          rw [UInt64.toNat_add]; omega
        have cond : (8 ≤ size ∧ size % 2 = 0 ∧ m'.read 6 + size ≤ m'.read 8) ↔
            (8 ≤ t.view.little ((m'.read 6).toNat + 4) 4 ∧
              t.view.little ((m'.read 6).toNat + 4) 4 % 2 = 0 ∧
              (m'.read 6).toNat + t.view.little ((m'.read 6).toNat + 4) 4 ≤ (m'.read 8).toNat) := by
          rw [← s, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, sum]
          simp only [UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        by_cases c : 8 ≤ size ∧ size % 2 = 0 ∧ m'.read 6 + size ≤ m'.read 8
        · replace e := (ite_eq_left (cond.mp c)).symm.trans e
          simp only [cursor] at e
          rw [ite_eq_left c]
          have c' := cond.mp c
          rw [← s] at c' e
          have a8 : (m'.read 6 + 8).toNat = (m'.read 6).toNat + 8 := by
            simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
          have cur : cursor (put (put (put m'.tick 9 (load t (m'.read 6))) 7 (m'.read 6 + size)) 6
              (m'.read 6 + 8)) = ⟨(m'.read 6).toNat + 8, (m'.read 6).toNat + size.toNat,
                (m'.read 8).toNat, t.view.little (m'.read 6).toNat 4⟩ := by
            simp [cursor, a8, sum, pg]
          have i4 : (m'.read 8).toNat ≤ n.toNat := i4
          refine ⟨?_, by simp [z], by simp [p1], by
            simp only [Mem.rounds_put, Mem.rounds_tick]; omega, by omega, ?_, ?_⟩
          · rw [cur]
            exact ⟨by simp only; omega, by simp only; omega, by simp only; omega, i4, c3,
              by simp only; omega⟩
          · rw [cur]; simp only; omega
          · rw [cur]; exact e
        · replace e := (ite_eq_right fun x => c (cond.mpr x)).symm.trans e
          rw [ite_eq_right c]
          subst e
          refine ⟨z, by simpa using p1, ⟨i1, i2, i3, i4, i5, i6⟩, fun _ most => ?_,
            by simp only [Mem.rounds_tick]; omega⟩
          have : cursor m'.tick = cursor m' := rfl
          rw [this]
          unfold Spec.Loader.walk
          simp only [same, same', b, ite_true]
          rw [ite_eq_right (b ▸ l), ite_eq_right fun x => c (cond.mpr (by simpa [cursor, b] using x))]
    · rw [ite_eq_right b] at e ⊢
      have ne : (m'.read 6).toNat ≠ (m'.read 7).toNat := fun x => b (UInt64.toNat_inj.mp x)
      have s := half_eq t (m'.read 6) (by omega)
      have sl := half_lt t (m'.read 6) (by omega)
      generalize t.half (m'.read 6) = entry at s sl
      have a2 : (m'.read 6 + 2).toNat = (m'.read 6).toNat + 2 := by
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
      have off : (m'.read 9 + entry % 4096).toNat = (m'.read 9).toNat + entry.toNat % 4096 := by
        simp only [UInt64.toNat_add, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow,
          Nat.reduceMod]
        omega
      have none_ : entry / 4096 = 0 ↔ t.view.little (cursor m').at_ 2 / 4096 = 0 := by
        rw [show (cursor m').at_ = (m'.read 6).toNat from rfl, ← s, ← UInt64.toNat_inj]
        simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      have good : (entry / 4096 = 10 ∧ m'.read 9 + entry % 4096 + 8 ≤ 4096 * m.read 1) ↔
          (t.view.little (cursor m').at_ 2 / 4096 = 10 ∧ (cursor m').page +
            t.view.little (cursor m').at_ 2 % 4096 + 8 ≤ 4096 * (m.read 1).toNat) := by
        have e1 : (entry / 4096).toNat = entry.toNat / 4096 := by simp
        have e2 : (m'.read 9 + entry % 4096 + 8).toNat =
            (m'.read 9).toNat + entry.toNat % 4096 + 8 := by
          rw [UInt64.toNat_add, off]
          simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
          omega
        have e3 : (4096 * m.read 1).toNat = 4096 * (m.read 1).toNat := by
          simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
          omega
        rw [show (cursor m').at_ = (m'.read 6).toNat from rfl, ← s, ← UInt64.toNat_inj,
          UInt64.le_iff_toNat_le, e1, e2, e3]
        exact Iff.rfl
      have sane' : Sane n.toNat { cursor m' with at_ := (cursor m').at_ + 2 } :=
        ⟨by simp only [cursor]; omega, i2, by simp only [cursor]; omega, i4, i5, i6⟩
      by_cases c : entry / 4096 = 0
      · rw [ite_eq_left (none_.mp c)] at e
        rw [ite_eq_left c]
        have cur : cursor (put m'.tick 6 (m'.read 6 + 2)) =
            { cursor m' with at_ := (cursor m').at_ + 2 } := by simp [cursor, a2]
        refine ⟨cur ▸ sane', by simp [z], by simp [p1], by
          simp only [Mem.rounds_put, Mem.rounds_tick]; omega, by omega, ?_, by rw [cur]; exact e⟩
        rw [cur]; simp only [cursor]; omega
      · rw [ite_eq_right fun x => c (none_.mpr x)] at e
        rw [ite_eq_right c]
        by_cases d : entry / 4096 = 10 ∧ m'.read 9 + entry % 4096 + 8 ≤ 4096 * m.read 1
        · rw [ite_eq_left (good.mp d)] at e
          rw [ite_eq_left d]
          subst e
          have cur : cursor (put (put (put m'.tick 6 (m'.read 6 + 2)) 13
              (m'.read 9 + entry % 4096)) 0 0) =
              { cursor m' with at_ := (cursor m').at_ + 2 } := by simp [cursor, a2]
          refine ⟨⟨by simp, ?_, cur⟩, by simp [p1], cur ▸ sane',
            fun x => absurd rfl (x _ _), by
              simp only [Mem.rounds_put, Mem.rounds_tick]; omega⟩
          simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
          rw [ite_eq_right (by decide), ite_eq_left trivial, off, s]; rfl
        · rw [ite_eq_right fun x => d (good.mpr x)] at e
          rw [ite_eq_right d]
          subst e
          refine ⟨z, by simpa using p1, ⟨i1, i2, i3, i4, i5, i6⟩, fun _ most => ?_,
            by simp only [Mem.rounds_tick]; omega⟩
          have : cursor m'.tick = cursor m' := rfl
          rw [this]
          unfold Spec.Loader.walk
          simp only [same, b, ite_false]
          rw [ite_eq_right fun x => c (none_.mpr x), ite_eq_right fun x => d (good.mpr x)]
  · rintro x m' ⟨-, -, -, -, -, le, -⟩
    omega
  · have e : (word m 8 - word m 6 + 1).toNat = (cursor m).last - (cursor m).at_ + 1 := by
      rw [Mem.word_eq, Mem.word_eq]
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := h
      simp only [cursor] at *
      simp only [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod]
      omega
    rw [e]
    have cur : cursor (m.put 0 2) = cursor m := by simp [cursor]
    rw [cur]
    exact ⟨h, by simp, by simp, by simp only [Mem.rounds_put]; omega, by omega, Nat.le_refl _, hx⟩

end LeanBoot.Core.Loader
