-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Hii
import LeanBoot.Spec.Hii
import LeanBoot.Memory.Refinement
import LeanBoot.Text.Refinement

/-!
# Texts: passing some of them

Every place is below 2^34, so the words of the core never wrap.
-/

namespace LeanBoot.Core.Hii

open Mem (word put)
open LeanBoot.Spec.Hii (texts)

variable {n w : UInt64} {m : Mem w}

theorem plus {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem at_little (t : Input n) (i : UInt64) : (t.at i).toNat = t.view.little i.toNat 1 := by
  rw [at_eq]; simp only [Bytes.little]; omega

theorem eq_nat {a b : UInt64} : a = b ↔ a.toNat = b.toNat := UInt64.toNat_inj.symm

/-- How many turns a loop from a place to another has. -/
theorem turns {stop place more : UInt64} (hs : stop.toNat < 2 ^ 35) (hm : more.toNat < 8) :
    ((if stop < place then 0 else stop - place) + more).toNat = stop.toNat - place.toNat + more.toNat := by
  by_cases c : stop < place
  · rw [ite_eq_left c]
    have := UInt64.lt_iff_toNat_lt.mp c
    rw [plus (by rw [UInt64.toNat_zero]; omega), UInt64.toNat_zero]; omega
  · rw [ite_eq_right c]
    have := mt UInt64.lt_iff_toNat_lt.mpr c
    have e : (stop - place).toNat = stop.toNat - place.toNat := by rw [UInt64.toNat_sub]; have := stop.toNat_lt; omega
    rw [plus (by omega), e]

theorem unit_eq (t : Input n) {wide x : UInt64} (hw : wide = 1 ∨ wide = 2) (hx : x.toNat < 2 ^ 35) :
    (unit t wide x).toNat = t.view.little x.toNat wide.toNat := by
  unfold unit
  rcases hw with rfl | rfl
  · exact at_little t x
  · exact half_eq t x (by omega)

theorem texts_succ (b : Bytes) (stop wide also turns count place : Nat) :
    texts b stop wide also (turns + 1) count place =
      if count = 0 then some place
      else if stop < place + wide then none
      else if b.little place wide = 0 ∨ b.little place wide = also then
        texts b stop wide also turns (count - 1) (place + wide)
      else texts b stop wide also turns count (place + wide) := rfl

/-- What passing texts leaves: where they end in word 21, or 0. -/
structure Passed (m m' : Mem w) (stop place : Nat) (T : Option Nat) : Prop where
  /-- Only two words change. -/
  keeps : ∀ j, j ≠ 20 → j ≠ 21 → m'.read j = m.read j
  /-- Where the texts end. -/
  right : match T with
    | none => m'.read 21 = 0 ∧ m'.rounds ≤ m.rounds + (stop - place) + 2
    | some e => (m'.read 21).toNat = e ∧ place ≤ e ∧ (e ≤ place ∨ e ≤ stop) ∧
      m'.rounds ≤ m.rounds + (e - place) + 1

/-- Passing texts, `f` being the units. -/
theorem after_loop {f : UInt64 → UInt64} {b : Bytes} {stop wide also count place most : UInt64}
    (hw : wide = 1 ∨ wide = 2) (hs : stop.toNat < 2 ^ 35) (hp : place.toNat < 2 ^ 35)
    (hf : ∀ x : UInt64, x.toNat < 2 ^ 35 → (f x).toNat = b.little x.toNat wide.toNat)
    (hm : most.toNat = stop.toNat - place.toNat + 2) :
    Passed m (loop most place (put (put m 20 count) 21 0) fun x m =>
      let left := word m 20
      if left = 0 then .stop (put m 21 x)
      else if stop < x + wide then .stop m
      else
        let u := f x
        if u = 0 ∨ u = also then .again (x + wide) (put m 20 (left - 1)) else .again (x + wide) m)
      stop.toNat place.toNat
      (texts b stop.toNat wide.toNat also.toNat (stop.toNat - place.toNat + 2) count.toNat place.toNat) := by
  rw [← hm]
  generalize hT : texts b stop.toNat wide.toNat also.toNat most.toNat count.toNat place.toNat = T
  have w1 : 1 ≤ wide.toNat ∧ wide.toNat ≤ 2 := by rcases hw with rfl | rfl <;> decide
  refine loop_rule (P := fun left x m' => (∀ j, j ≠ 20 → j ≠ 21 → m'.read j = m.read j) ∧
      m'.read 21 = 0 ∧ place.toNat ≤ x.toNat ∧ (x.toNat ≤ place.toNat ∨ x.toNat ≤ stop.toNat) ∧
      m'.rounds + place.toNat ≤ m.rounds + x.toNat ∧ x.toNat + 2 ≤ most.toNat + place.toNat + 2 ∧
      m'.rounds + left ≤ m.rounds + most.toNat ∧
      texts b stop.toNat wide.toNat also.toNat left (m'.read 20).toNat x.toNat = T)
    (Q := fun m' => Passed m m' stop.toNat place.toNat T) ?_ ?_ ?_
  · rintro left x m' ⟨k, z, h1, h2, h3, h4, h5, e⟩
    rw [texts_succ] at e
    dsimp only
    rw [show word m'.tick 20 = m'.read 20 from Mem.word_eq ..]
    generalize r20 : m'.read 20 = c at e
    have c0 : c = 0 ↔ c.toNat = 0 := eq_nat
    by_cases hc : c.toNat = 0
    · rw [ite_eq_left (c0.mpr hc)]
      rw [ite_eq_left hc] at e
      subst e
      refine ⟨fun j a b => ?_, ?_⟩
      · rw [Mem.read_put]; exact (ite_eq_right b).trans (k j a b)
      · refine ⟨?_, h1, h2, by rw [Mem.rounds_put, Mem.rounds_tick]; omega⟩
        rw [Mem.read_put]; exact congrArg UInt64.toNat (ite_eq_left rfl)
    · rw [ite_eq_right (mt c0.mp hc)]
      rw [ite_eq_right hc] at e
      have xw : (x + wide).toNat = x.toNat + wide.toNat := plus (by omega)
      have cs : stop < x + wide ↔ stop.toNat < x.toNat + wide.toNat := by rw [UInt64.lt_iff_toNat_lt, xw]
      by_cases hs' : stop.toNat < x.toNat + wide.toNat
      · rw [ite_eq_left (cs.mpr hs')]
        rw [ite_eq_left hs'] at e
        subst e
        exact ⟨k, z, by rw [Mem.rounds_tick]; omega⟩
      · rw [ite_eq_right (mt cs.mp hs')]
        rw [ite_eq_right hs'] at e
        have hu := hf x (by omega)
        generalize f x = u at hu
        rw [← hu] at e
        have cu : (u = 0 ∨ u = also) ↔ (u.toNat = 0 ∨ u.toNat = also.toNat) := by
          rw [eq_nat, eq_nat (a := u) (b := also)]; exact Iff.rfl
        by_cases hu' : u.toNat = 0 ∨ u.toNat = also.toNat
        · rw [ite_eq_left (cu.mpr hu')]
          rw [ite_eq_left hu'] at e
          refine ⟨fun j a b => ?_, ?_, by omega, by omega, by rw [Mem.rounds_put, Mem.rounds_tick]; omega,
            by omega, by rw [Mem.rounds_put, Mem.rounds_tick]; omega, ?_⟩
          · rw [Mem.read_put]; exact (ite_eq_right a).trans (k j a b)
          · rw [Mem.read_put]; exact (ite_eq_right (by decide)).trans z
          · rw [Mem.read_put, xw, ite_eq_left (show 20 = (20 : UInt64).toNat from rfl)]
            rw [show (c - 1).toNat = c.toNat - 1 by
              rw [UInt64.toNat_sub, UInt64.toNat_one]; have := c.toNat_lt; omega]
            exact e
        · rw [ite_eq_right (mt cu.mp hu')]
          rw [ite_eq_right hu'] at e
          refine ⟨k, z, by omega, by omega, by rw [Mem.rounds_tick]; omega, by omega,
            by rw [Mem.rounds_tick]; omega, by rw [xw, Mem.read_tick, r20]; exact e⟩
  · rintro x m' ⟨k, z, h1, h2, h3, h4, h5, e⟩
    have e : none = T := e
    subst e
    exact ⟨k, z, by omega⟩
  · refine ⟨fun j a b => ?_, ?_, Nat.le_refl _, .inl (Nat.le_refl _), Nat.le_refl _, by omega, Nat.le_refl _, ?_⟩
    · rw [Mem.read_put, Mem.read_put]; exact (ite_eq_right b).trans (ite_eq_right a)
    · rw [Mem.read_put]; exact ite_eq_left rfl
    · rw [Mem.read_put, Mem.read_put]; exact hT

theorem after_did (t : Input n) {stop wide also count place : UInt64} (hw : wide = 1 ∨ wide = 2)
    (hs : stop.toNat < 2 ^ 35) (hp : place.toNat < 2 ^ 35) :
    Passed m (after t stop wide also count place m) stop.toNat place.toNat
      (Spec.Hii.after t.view stop.toNat wide.toNat also.toNat count.toNat place.toNat) :=
  after_loop hw hs hp (fun _ hx => unit_eq t hw hx) (turns hs (by decide))

/-- Texts that end do so inside, and each takes a unit or more. -/
theorem texts_some {b : Bytes} {stop wide also : Nat} : ∀ {turns count place e : Nat},
    texts b stop wide also turns count place = some e →
      place ≤ e ∧ (count = 0 → e = place) ∧ (count ≠ 0 → place + wide ≤ e ∧ e ≤ stop) := by
  intro turns
  induction turns with
  | zero => intro count place e h; cases h
  | succ turns ih =>
    intro count place e h
    rw [texts_succ] at h
    split at h
    next z => cases h; exact ⟨Nat.le_refl _, fun _ => rfl, fun g => absurd z g⟩
    next z =>
      split at h
      next => cases h
      next c =>
        split at h
        all_goals
          obtain ⟨h1, h2, h3⟩ := ih h
          refine ⟨by omega, fun g => absurd g z, fun _ => ⟨by omega, ?_⟩⟩
        · by_cases g : count - 1 = 0
          · rw [h2 g]; omega
          · exact (h3 g).2
        · exact (h3 z).2

end LeanBoot.Core.Hii
