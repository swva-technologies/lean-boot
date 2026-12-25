-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Hii.Walk

/-!
# Packages of strings: the whole package, a number, a string and a font
-/

namespace LeanBoot.Core.Hii

open Mem (word put)
open LeanBoot.Spec.Hii (Block Walk walk Named Text follow)

variable {n w : UInt64} {m : Mem w}

/-- What a walk that found a block has found. -/
theorem walk_found {b : Bytes} {stop number fonts : Nat} : ∀ {turns place first top : Nat},
    (walk b stop number fonts turns place first top).kind = 2 →
      let a := walk b stop number fonts turns place first top
      first ≤ a.first ∧ a.found = Spec.Hii.block b stop a.place ∧
        (fonts = 1 ∧ a.found.kind = 5 ∨ a.first ≤ number ∧ number < a.first + a.found.count) := by
  intro turns
  induction turns with
  | zero => intro place first top h; cases h
  | succ turns ih =>
    intro place first top h
    dsimp only
    rw [walk_succ] at h ⊢
    split at h
    next => cases h
    next c0 =>
    rw [ite_eq_right c0]
    split at h
    next => cases h
    next c1 =>
    rw [ite_eq_right c1]
    split at h
    next => cases h
    next c2 =>
    rw [ite_eq_right c2]
    split at h
    next c3 => rw [ite_eq_left c3]; exact ⟨Nat.le_refl _, rfl, c3⟩
    next c3 =>
      rw [ite_eq_right c3]
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2⟩

/-- Where the texts of a block start is not far. -/
theorem Sound.start {c : Block} {stop place : Nat} (h : Sound c stop place) :
    c.start < stop + 2 ^ 32 + 15 ∧ (c.wide = 1 ∨ c.wide = 2) ∧ c.limit ≤ stop := by
  obtain ⟨g, sa, e, -⟩ := h.head
  have := sa.starts
  have := h.next
  rw [e]
  exact ⟨by dsimp only; omega, sa.wide, sa.low⟩

/-! ## The whole package -/

/-- What reading all of a package leaves. -/
structure Wholly (m m' : Mem w) (p stop : Nat) (S : Option Spec.Hii.Strings) : Prop where
  /-- Words 11 to 29 are its own. -/
  keeps : ∀ j, j < 11 ∨ 29 < j → m'.read j = m.read j
  /-- The answer. -/
  right : match S with
    | none => m'.read 27 = 0
    | some s => m'.read 27 = 1 ∧ (m'.read 28).toNat = s.languages ∧ (m'.read 29).toNat = s.language ∧
      (m'.read 22).toNat = s.numbers ∧ (m'.read 25).toNat = s.place ∧ (m'.read 23).toNat = s.font
  /-- It makes at most two rounds for each byte. -/
  rounds : m'.rounds ≤ m.rounds + 2 * (stop - p) + 7

theorem pred {a : UInt64} {k : Nat} (h : a.toNat = k) (z : 0 < k) : (a - 1).toNat = k - 1 := by
  have := a.toNat_lt
  rw [UInt64.toNat_sub, UInt64.toNat_one]; omega

theorem strings_did (t : Input n) {p stop : UInt64} (hs : stop.toNat < 2 ^ 33) (hp : p.toNat < 2 ^ 32) :
    Wholly m (strings t p stop m) p.toNat stop.toNat (Spec.Hii.strings t.view p.toNat stop.toNat) := by
  have p8 : (p + 8).toNat = p.toNat + 8 :=
    plus (by simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
  have p46 : (p + 46).toNat = p.toNat + 46 :=
    plus (by simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
  have w8 : (t.word (p + 8)).toNat = t.view.little (p.toNat + 8) 4 := by
    rw [word_eq t _ (by rw [p8]; omega), p8]
  have lt := little_lt t.view 4 (p.toNat + 8)
  have bl : (p + t.word (p + 8)).toNat = Spec.Hii.blocks t.view p.toNat := by
    rw [plus (by omega), w8]; rfl
  have low : p.toNat ≤ Spec.Hii.blocks t.view p.toNat := Nat.le_add_right _ _
  have high : Spec.Hii.blocks t.view p.toNat < 2 ^ 33 := by unfold Spec.Hii.blocks; omega
  unfold strings Spec.Hii.strings
  dsimp only
  rw [← bl] at low high ⊢
  generalize p + t.word (p + 8) = blocks at low high
  have r0 : (put m 27 0).read 27 = 0 := read_same
  have k0 : ∀ j, j ≠ 27 → (put m 27 0).read j = m.read j := fun j hj => read_other hj
  have q0 : (put m 27 0).rounds = m.rounds := rfl
  generalize put m 27 0 = m0 at r0 k0 q0
  have c1 : stop < blocks ↔ stop.toNat < blocks.toNat := UInt64.lt_iff_toNat_lt
  by_cases d1 : stop.toNat < blocks.toNat
  · rw [ite_eq_left (c1.mpr d1), ite_eq_left d1]
    exact ⟨fun j hj => k0 j (by omega), r0, by omega⟩
  rw [ite_eq_right (mt c1.mp d1), ite_eq_right d1]
  obtain ⟨ak, ar⟩ := after_did (m := m0) t (stop := blocks) (wide := 1) (also := 0) (count := 1)
    (place := p + 46) (.inl rfl) (by omega) (by omega)
  rw [p46] at ar
  generalize after t blocks 1 0 1 (p + 46) m0 = m1 at ak ar
  simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at ar ⊢
  generalize hA : Spec.Hii.after t.view blocks.toNat 1 0 1 (p.toNat + 46) = A at ar
  cases A with
  | none =>
    dsimp only at ar ⊢
    rw [ite_eq_left ar.1]
    exact ⟨fun j hj => (ak j (by omega) (by omega)).trans (k0 j (by omega)),
      (ak 27 (by decide) (by decide)).trans r0, by omega⟩
  | some e =>
  obtain ⟨e1, e2, e3, e4⟩ := ar
  have s1 := (texts_some hA).2.2 (by decide)
  dsimp only
  rw [ite_eq_right (show ¬ m1.read 21 = 0 by
    rw [eq_nat, e1]; exact Nat.ne_of_gt (by rw [UInt64.toNat_zero]; omega))]
  have v1 := pred e1 (by omega)
  generalize m1.read 21 - 1 = languages at v1
  obtain ⟨bk, br⟩ := after_did (m := put m1 28 languages) t (stop := blocks) (wide := 1) (also := 0x3b)
    (count := 1) (place := p + 46) (.inl rfl) (by omega) (by omega)
  rw [p46, Mem.rounds_put] at br
  generalize after t blocks 1 0x3b 1 (p + 46) (put m1 28 languages) = m2 at bk br
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at br ⊢
  have k2 : ∀ j, j < 20 ∨ 21 < j ∧ j ≠ 27 ∧ j ≠ 28 → m2.read j = m.read j := fun j hj => by
    rw [bk j (by omega) (by omega), read_other (by simp; omega), ak j (by omega) (by omega), k0 j (by omega)]
  have r2 : m2.read 27 = 0 := by
    rw [bk 27 (by decide) (by decide), read_other (by decide), ak 27 (by decide) (by decide), r0]
  have l2 : (m2.read 28).toNat = e - 1 := by
    rw [bk 28 (by decide) (by decide)]; exact (congrArg UInt64.toNat read_same).trans v1
  generalize hB : Spec.Hii.after t.view blocks.toNat 1 59 1 (p.toNat + 46) = B at br
  cases B with
  | none =>
    dsimp only at br ⊢
    rw [ite_eq_left br.1]
    exact ⟨fun j hj => k2 j (by omega), r2, by omega⟩
  | some f =>
  obtain ⟨f1, f2, f3, f4⟩ := br
  have s2 := (texts_some hB).2.2 (by decide)
  dsimp only
  rw [ite_eq_right (show ¬ m2.read 21 = 0 by
    rw [eq_nat, f1]; exact Nat.ne_of_gt (by rw [UInt64.toNat_zero]; omega))]
  have v2 := pred f1 (by omega)
  generalize m2.read 21 - 1 = language at v2
  obtain ⟨ck, cr, cs, -, cn⟩ := go_did (m := put m2 29 language) t (stop := stop) (number := 0) (fonts := 0)
    (place := blocks) hs high
  rw [Mem.rounds_put] at cn
  generalize go t stop 0 0 blocks (put m2 29 language) = m3 at ck cr cs cn
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at cr cs ⊢
  generalize Spec.Hii.go t.view stop.toNat 0 0 blocks.toNat = W at cr cs
  have k3 : ∀ j, j < 11 ∨ 29 < j → m3.read j = m.read j := fun j hj => by
    rw [ck j (by omega), read_other (by simp; omega), k2 j (by omega)]
  have r3 : m3.read 27 = 0 := by rw [ck 27 (by decide), read_other (by decide), r2]
  have cond : m3.read 24 = 1 ↔ W.kind = 1 := by rw [eq_nat, cr]; exact Iff.rfl
  by_cases d2 : W.kind = 1
  · rw [ite_eq_left (cond.mpr d2), ite_eq_left d2]
    obtain ⟨g1, g2, g3⟩ := cs (by omega)
    refine ⟨fun j hj => (read_other (by simp; omega)).trans (k3 j hj), ⟨read_same, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [read_other (by decide), ck 28 (by decide), read_other (by decide)]; exact l2
    · rw [read_other (by decide), ck 29 (by decide)]; exact (congrArg UInt64.toNat read_same).trans v2
    · rw [read_other (by decide)]; exact g2
    · rw [read_other (by decide)]; exact g1
    · rw [read_other (by decide)]; exact g3
    · rw [Mem.rounds_put]; omega
  · rw [ite_eq_right (mt cond.mp d2), ite_eq_right d2]
    exact ⟨k3, r3, by omega⟩

end LeanBoot.Core.Hii
