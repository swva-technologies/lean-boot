-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Hii.Blocks

/-!
# From block to block
-/

namespace LeanBoot.Core.Hii

open Mem (word put)
open LeanBoot.Spec.Hii (Block Walk walk)

variable {n w : UInt64} {m : Mem w}

theorem walk_succ (b : Bytes) (stop number fonts turns place first top : Nat) :
    walk b stop number fonts (turns + 1) place first top =
      if (Spec.Hii.block b stop place).kind = 0 then { kind := 0 }
      else if (Spec.Hii.block b stop place).kind = 1 then { kind := 1, place, first, top }
      else if 0x10000 < first + (Spec.Hii.block b stop place).count then { kind := 0 }
      else if fonts = 1 ∧ (Spec.Hii.block b stop place).kind = 5 ∨
          first ≤ number ∧ number < first + (Spec.Hii.block b stop place).count then
        { kind := 2, place, first, top, found := Spec.Hii.block b stop place }
      else walk b stop number fonts turns (Spec.Hii.block b stop place).next
        (first + (Spec.Hii.block b stop place).count)
        (if (Spec.Hii.block b stop place).kind = 5 ∧ top < (Spec.Hii.block b stop place).font then
          (Spec.Hii.block b stop place).font else top) := rfl

/-- What a walk leaves. -/
structure Walked (m m' : Mem w) (stop place : Nat) (a : Walk) : Prop where
  /-- Words 11 to 25 are its own. -/
  keeps : ∀ j, j < 11 ∨ 25 < j → m'.read j = m.read j
  /-- How it ended. -/
  kind : (m'.read 24).toNat = a.kind
  /-- Where it stands. -/
  rest : a.kind ≠ 0 → (m'.read 25).toNat = a.place ∧ (m'.read 22).toNat = a.first ∧
    (m'.read 23).toNat = a.top
  /-- What it found. -/
  found : a.kind = 2 → Holds m' a.found ∧ 2 ≤ a.found.kind ∧ Sound a.found stop a.place
  /-- It makes at most two rounds for each byte. -/
  rounds : m'.rounds ≤ m.rounds + 2 * (stop - place) + 3

theorem Holds.same {m m' : Mem w} {c : Block} (h : Holds m c)
    (k : ∀ j, 11 ≤ j → j ≤ 19 → m'.read j = m.read j) : Holds m' c := by
  obtain ⟨a, b⟩ := h
  refine ⟨by rw [k 11 (by decide) (by decide)]; exact a, fun g => ?_⟩
  rw [k 12 (by decide) (by decide), k 13 (by decide) (by decide), k 14 (by decide) (by decide),
    k 15 (by decide) (by decide), k 16 (by decide) (by decide), k 17 (by decide) (by decide),
    k 18 (by decide) (by decide), k 19 (by decide) (by decide)]
  exact b g

theorem read_other {m : Mem w} {i v : UInt64} {h : i.toNat < 32} {j : Nat} (e : j ≠ i.toNat) :
    (put m i v h).read j = m.read j := by rw [Mem.read_put]; exact ite_eq_right e

theorem read_same {m : Mem w} {i v : UInt64} {h : i.toNat < 32} : (put m i v h).read i.toNat = v := by
  rw [Mem.read_put]; exact ite_eq_left rfl

theorem go_did (t : Input n) {stop number fonts place : UInt64} (hs : stop.toNat < 2 ^ 33)
    (hp : place.toNat < 2 ^ 33) :
    Walked m (go t stop number fonts place m) stop.toNat place.toNat
      (Spec.Hii.go t.view stop.toNat number.toNat fonts.toNat place.toNat) := by
  unfold go Spec.Hii.go
  have ht := turns (stop := stop) (place := place) (more := 1) (by omega) (by decide)
  rw [show (1 : UInt64).toNat = 1 from rfl] at ht
  rw [← ht]
  generalize (if stop < place then 0 else stop - place) + 1 = most at ht
  generalize hT : walk t.view stop.toNat number.toNat fonts.toNat most.toNat place.toNat 1 0 = T
  refine loop_rule (P := fun left x m' => (∀ j, j < 11 ∨ 25 < j → m'.read j = m.read j) ∧
      m'.read 24 = 0 ∧ place.toNat ≤ x.toNat ∧ (x.toNat ≤ place.toNat ∨ x.toNat ≤ stop.toNat) ∧
      (m'.read 22).toNat ≤ 0x10000 ∧ m'.rounds + 2 * place.toNat ≤ m.rounds + 2 * x.toNat ∧
      walk t.view stop.toNat number.toNat fonts.toNat left x.toNat (m'.read 22).toNat (m'.read 23).toNat = T)
    (Q := fun m' => Walked m m' stop.toNat place.toNat T) ?_ ?_ ?_
  · rintro left x m' ⟨k, z, h1, h2, h3, h4, e⟩
    rw [walk_succ] at e
    dsimp only
    obtain ⟨bk, hb, br, bs⟩ := block_did (m := m'.tick) t (stop := stop) (place := x) hs (by omega)
    generalize block t stop x m'.tick = m1 at bk hb br bs
    generalize Spec.Hii.block t.view stop.toNat x.toNat = c at e hb br bs
    rw [Mem.rounds_tick] at br
    have rw1 : ∀ i (hi : i.toNat < 32), word m1 i hi = m1.read i.toNat := fun i hi => Mem.word_eq ..
    simp only [rw1, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have b22 : m1.read 22 = m'.read 22 := bk 22 (by decide)
    have b23 : m1.read 23 = m'.read 23 := bk 23 (by decide)
    have b24 : m1.read 24 = 0 := (bk 24 (by decide)).trans z
    have kk : ∀ j, j < 11 ∨ 25 < j → m1.read j = m.read j := fun j hj => (bk j (by omega)).trans (k j hj)
    rw [b22, b23]
    have fails : m1.rounds ≤ m.rounds + 2 * (stop.toNat - place.toNat) + 3 →
        Walked m m1 stop.toNat place.toNat { kind := 0 } := fun r =>
      ⟨kk, by rw [b24]; rfl, fun g => absurd rfl g, fun g => absurd g (by decide), r⟩
    by_cases c0 : c.kind = 0
    · rw [ite_eq_left (show m1.read 11 = 0 by rw [eq_nat, hb.kind, c0]; rfl)]
      rw [ite_eq_left c0] at e
      subst e
      rw [ite_eq_left (by omega)] at br
      exact fails (by omega)
    rw [ite_eq_right (show ¬ m1.read 11 = 0 by rw [eq_nat, hb.kind]; exact c0)]
    rw [ite_eq_right c0] at e
    by_cases c1 : c.kind = 1
    · rw [ite_eq_left (show m1.read 11 = 1 by rw [eq_nat, hb.kind, c1]; rfl)]
      rw [ite_eq_left c1] at e
      subst e
      rw [ite_eq_left (by omega)] at br
      refine ⟨fun j hj => ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩, fun g => absurd (show 1 = 2 from g) (by decide), ?_⟩
      · rw [read_other (by simp; omega), read_other (by simp; omega)]; exact kk j hj
      · rw [read_other (by decide)]; exact congrArg UInt64.toNat read_same
      · exact congrArg UInt64.toNat read_same
      · rw [read_other (by decide), read_other (by decide), b22]
      · rw [read_other (by decide), read_other (by decide), b23]
      · rw [Mem.rounds_put, Mem.rounds_put]; omega
    rw [ite_eq_right (show ¬ m1.read 11 = 1 by rw [eq_nat, hb.kind]; exact c1)]
    rw [ite_eq_right c1] at e
    have two : 2 ≤ c.kind := by omega
    rw [ite_eq_right (by omega)] at br
    have so := bs two
    obtain ⟨o1, o2⟩ := so.next
    obtain ⟨r12, r13, r14, r15, r16, r17, r18, r19⟩ := hb.rest two
    have ct : c.count < 65536 := by
      obtain ⟨h, sa, eq, -⟩ := so.head
      have := sa.count
      rw [eq]; exact this
    generalize m'.read 22 = first at *
    generalize m'.read 23 = top at *
    have nx : (first + m1.read 14).toNat = first.toNat + c.count := by rw [plus (by omega), r14]
    rw [← nx] at e
    generalize first + m1.read 14 = next at *
    have c2 : 0x10000 < next ↔ 0x10000 < next.toNat := by rw [UInt64.lt_iff_toNat_lt]; exact Iff.rfl
    by_cases d2 : 0x10000 < next.toNat
    · rw [ite_eq_left (c2.mpr d2)]
      rw [ite_eq_left d2] at e
      subst e
      exact fails (by omega)
    rw [ite_eq_right (mt c2.mp d2)]
    rw [ite_eq_right d2] at e
    have k5 : m1.read 11 = 5 ↔ c.kind = 5 := by rw [eq_nat, hb.kind]; exact Iff.rfl
    have c3 : (fonts = 1 ∧ m1.read 11 = 5 ∨ first ≤ number ∧ number < next) ↔
        (fonts.toNat = 1 ∧ c.kind = 5 ∨ first.toNat ≤ number.toNat ∧ number.toNat < next.toNat) := by
      rw [k5, eq_nat, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]; exact Iff.rfl
    by_cases d3 : fonts.toNat = 1 ∧ c.kind = 5 ∨ first.toNat ≤ number.toNat ∧ number.toNat < next.toNat
    · rw [ite_eq_left (c3.mpr d3)]
      rw [ite_eq_left d3] at e
      subst e
      refine ⟨fun j hj => ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩, fun _ => ⟨hb.same fun j a b => ?_, two, so⟩, ?_⟩
      · rw [read_other (by simp; omega), read_other (by simp; omega)]; exact kk j hj
      · rw [read_other (by decide)]; exact congrArg UInt64.toNat read_same
      · exact congrArg UInt64.toNat read_same
      · rw [read_other (by decide), read_other (by decide), b22]
      · rw [read_other (by decide), read_other (by decide), b23]
      · rw [read_other (by simp; omega), read_other (by simp; omega)]
      · rw [Mem.rounds_put, Mem.rounds_put]; omega
    rw [ite_eq_right (mt c3.mp d3)]
    rw [ite_eq_right d3] at e
    refine ⟨fun j hj => ?_, ?_, by omega, by omega, ?_, by rw [Mem.rounds_put, Mem.rounds_put]; omega, ?_⟩
    · rw [read_other (by simp; omega), read_other (by simp; omega)]; exact kk j hj
    · rw [read_other (by decide), read_other (by decide)]; exact b24
    · rw [read_other (by decide)]
      exact Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat read_same)) (by omega)
    · have a22 : ∀ v, (put (put m1 22 next) 23 v).read 22 = next := fun v => by
        rw [read_other (by decide)]; exact read_same
      have a23 : ∀ v, (put (put m1 22 next) 23 v).read 23 = v := fun v => read_same
      rw [a22, a23, r15]
      have c4 : (m1.read 11 = 5 ∧ top < m1.read 12) ↔ (c.kind = 5 ∧ top.toNat < c.font) := by
        rw [k5, UInt64.lt_iff_toNat_lt, r12]
      rw [show (if m1.read 11 = 5 ∧ top < m1.read 12 then m1.read 12 else top).toNat =
          if c.kind = 5 ∧ top.toNat < c.font then c.font else top.toNat by
        by_cases g : c.kind = 5 ∧ top.toNat < c.font
        · rw [ite_eq_left (c4.mpr g), ite_eq_left g, r12]
        · rw [ite_eq_right (mt c4.mp g), ite_eq_right g]]
      exact e
  · rintro x m' ⟨k, z, h1, h2, h3, h4, e⟩
    have e : ({ kind := 0 } : Walk) = T := e
    subst e
    exact ⟨k, by rw [z]; rfl, fun g => absurd rfl g, fun g => absurd g (by decide), by omega⟩
  · refine ⟨fun j hj => ?_, read_same, Nat.le_refl _, .inl (Nat.le_refl _), ?_, Nat.le_refl _, ?_⟩
    · rw [read_other (by simp; omega), read_other (by simp; omega), read_other (by simp; omega)]
    · rw [read_other (by decide), read_other (by decide)]
      exact Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat read_same)) (by decide)
    · have a22 : (put (put (put m 22 1) 23 0) 24 0).read 22 = 1 := by
        rw [read_other (by decide), read_other (by decide)]; exact read_same
      have a23 : (put (put (put m 22 1) 23 0) 24 0).read 23 = 0 := by
        rw [read_other (by decide)]; exact read_same
      rw [a22, a23]; exact hT

end LeanBoot.Core.Hii
