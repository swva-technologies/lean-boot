-- SPDX-License-Identifier: MIT
import LeanBoot.DeviceTree.Refinement.Linked
import LeanBoot.Hii.Impl
import LeanBoot.Hii.Spec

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

/-!
# Blocks of strings: reading one
-/

namespace LeanBoot.Core.Hii

open Mem (word put)
open LeanBoot.Spec.Hii (Block wrong)

variable {n w : UInt64} {m : Mem w}

/-- The words that hold a block say what the specification says. -/
structure Holds (m : Mem w) (c : Block) : Prop where
  /-- The kind is always there. -/
  kind : (m.read 11).toNat = c.kind
  /-- The rest is there if there is a block. -/
  rest : 2 ≤ c.kind → (m.read 12).toNat = c.font ∧ (m.read 13).toNat = c.from_ ∧
    (m.read 14).toNat = c.count ∧ (m.read 15).toNat = c.next ∧ (m.read 16).toNat = c.many ∧
    (m.read 17).toNat = c.start ∧ (m.read 18).toNat = c.limit ∧ (m.read 19).toNat = c.wide

/-- What a head leaves. -/
structure Headed (m m' : Mem w) (c : Block) : Prop where
  /-- It writes nothing but the block. -/
  keeps : ∀ j, j < 11 ∨ 19 < j → m'.read j = m.read j
  /-- It has no loop. -/
  rounds : m'.rounds = m.rounds
  /-- The block. -/
  holds : Holds m' c

theorem headed_kind {k : UInt64} {c : Block} (h : k.toNat = c.kind) (lt : c.kind < 2) :
    Headed m (put m 11 k) c := by
  refine ⟨fun j hj => ?_, rfl, ?_, fun g => absurd g (by omega)⟩
  · rw [Mem.read_put]; exact ite_eq_right (by rintro rfl; simp at hj)
  · rw [Mem.read_put]; exact (congrArg UInt64.toNat (ite_eq_left rfl)).trans h

theorem headed_leave {kind font from_ count next many start limit wide : UInt64} {c : Block}
    (h1 : kind.toNat = c.kind) (h2 : font.toNat = c.font) (h3 : from_.toNat = c.from_)
    (h4 : count.toNat = c.count) (h5 : next.toNat = c.next) (h6 : many.toNat = c.many)
    (h7 : start.toNat = c.start) (h8 : limit.toNat = c.limit) (h9 : wide.toNat = c.wide) :
    Headed m (leave m kind font from_ count next many start limit wide) c := by
  unfold leave
  refine ⟨fun j hj => ?_, rfl, ?_, fun _ => ?_⟩
  · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    repeat rw [ite_eq_right (by omega)]
  · simpa only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff,
      reduceIte] using h1
  · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
    exact ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem headed_extended (t : Input n) {stop place head length : UInt64} (hp : place.toNat < 2 ^ 33)
    (hh : head.toNat < 8) (hl : length.toNat < 2 ^ 32) :
    Headed m (extended t stop place head length m)
      (Spec.Hii.extended t.view stop.toNat place.toNat head.toNat length.toNat) := by
  unfold extended Spec.Hii.extended
  have pl : (place + length).toNat = place.toNat + length.toNat := plus (by omega)
  have p1 : (place + 1).toNat = place.toNat + 1 := plus (by rw [UInt64.toNat_one]; omega)
  have ph : (place + head).toNat = place.toNat + head.toNat := plus (by omega)
  have c1 : (length < head ∨ stop < place + length) ↔
      (length.toNat < head.toNat ∨ stop.toNat < place.toNat + length.toNat) := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, pl]
  by_cases d : length.toNat < head.toNat ∨ stop.toNat < place.toNat + length.toNat
  · rw [ite_eq_left (c1.mpr d), ite_eq_left d]
    exact headed_kind rfl (by decide)
  · rw [ite_eq_right (mt c1.mp d), ite_eq_right d]
    have c2 : t.at (place + 1) = 0x40 ↔ t.view.little (place.toNat + 1) 1 = 0x40 := by
      rw [eq_nat, at_little, p1]; exact Iff.rfl
    by_cases e : t.view.little (place.toNat + 1) 1 = 0x40
    · rw [ite_eq_left (c2.mpr e), ite_eq_left e]
      refine headed_leave rfl (by rw [at_little, ph]) ?_ rfl pl rfl ?_ pl rfl
      · rw [plus (by rw [ph, UInt64.toNat_one]; omega), ph]; rfl
      · rw [plus (by rw [ph]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega), ph]; rfl
    · rw [ite_eq_right (mt c2.mp e), ite_eq_right e]
      exact headed_leave rfl rfl rfl rfl pl rfl pl rfl rfl

theorem headed_textual {stop wide font count start : UInt64} {k1 k2 k3 k4 : Nat}
    (h1 : wide.toNat = k1) (h2 : font.toNat = k2) (h3 : count.toNat = k3) (h4 : start.toNat = k4) :
    Headed m (textual stop wide font count start m) (Spec.Hii.textual stop.toNat k1 k2 k3 k4) :=
  headed_leave rfl h2 h4 h3 rfl h3 h4 rfl h1

theorem head_did (t : Input n) {stop place : UInt64} (hp : place.toNat < 2 ^ 33) :
    Headed m (head t stop place m) (Spec.Hii.head t.view stop.toNat place.toNat) := by
  have small : ∀ k : UInt64, k.toNat < 8 → (place + k).toNat = place.toNat + k.toNat :=
    fun k h => plus (by omega)
  have p1 := small 1 (by decide)
  have p2 := small 2 (by decide)
  have p3 := small 3 (by decide)
  have p4 := small 4 (by decide)
  have s0 := at_little t place
  have b1 : (t.at (place + 1)).toNat = t.view.little (place.toNat + 1) 1 := by rw [at_little, p1]; rfl
  have b2 : (t.at (place + 2)).toNat = t.view.little (place.toNat + 2) 1 := by rw [at_little, p2]; rfl
  have h1 : (t.half (place + 1)).toNat = t.view.little (place.toNat + 1) 2 := by
    rw [half_eq t _ (by rw [p1, UInt64.toNat_one]; omega), p1]; rfl
  have h2 : (t.half (place + 2)).toNat = t.view.little (place.toNat + 2) 2 := by
    rw [half_eq t _ (by rw [p2]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega), p2]; rfl
  have l2 : (t.word (place + 2)).toNat = t.view.little (place.toNat + 2) 4 := by
    rw [word_eq t _ (by rw [p2]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega), p2]; rfl
  unfold head Spec.Hii.head
  dsimp only
  rw [← s0]
  generalize t.at place = sort
  have cp : stop ≤ place ↔ stop.toNat ≤ place.toNat := UInt64.le_iff_toNat_le
  have eqs : ∀ k : UInt64, sort = k ↔ sort.toNat = k.toNat := fun _ => eq_nat
  have mod : ∀ k : UInt64, sort % 4 = k ↔ sort.toNat % 4 = k.toNat := fun k => by
    rw [eq_nat, UInt64.toNat_mod]; exact Iff.rfl
  by_cases c0 : stop.toNat ≤ place.toNat
  · rw [ite_eq_left (cp.mpr c0), ite_eq_left c0]; exact headed_kind rfl (by decide)
  rw [ite_eq_right (mt cp.mp c0), ite_eq_right c0]
  by_cases c1 : sort.toNat = 0
  · rw [ite_eq_left ((eqs 0).mpr c1), ite_eq_left c1]; exact headed_kind rfl (by decide)
  rw [ite_eq_right (mt (eqs 0).mp c1), ite_eq_right c1]
  have ct : (0x10 ≤ sort ∧ sort < 0x18) ↔ (0x10 ≤ sort.toNat ∧ sort.toNat < 0x18) := by
    rw [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]; exact Iff.rfl
  by_cases c2 : 0x10 ≤ sort.toNat ∧ sort.toNat < 0x18
  · rw [ite_eq_left (ct.mpr c2), ite_eq_left c2]
    have wd : (if sort < 0x14 then 1 else 2 : UInt64).toNat = if sort.toNat < 0x14 then 1 else 2 := by
      have : sort < 0x14 ↔ sort.toNat < 0x14 := by rw [UInt64.lt_iff_toNat_lt]; exact Iff.rfl
      by_cases d : sort.toNat < 0x14
      · rw [ite_eq_left (this.mpr d), ite_eq_left d]; rfl
      · rw [ite_eq_right (mt this.mp d), ite_eq_right d]; rfl
    by_cases d0 : sort.toNat % 4 = 0
    · rw [ite_eq_left ((mod 0).mpr d0), ite_eq_left d0]; exact headed_textual wd rfl rfl p1
    rw [ite_eq_right (mt (mod 0).mp d0), ite_eq_right d0]
    by_cases d1 : sort.toNat % 4 = 1
    · rw [ite_eq_left ((mod 1).mpr d1), ite_eq_left d1]; exact headed_textual wd b1 rfl p2
    rw [ite_eq_right (mt (mod 1).mp d1), ite_eq_right d1]
    by_cases d2 : sort.toNat % 4 = 2
    · rw [ite_eq_left ((mod 2).mpr d2), ite_eq_left d2]; exact headed_textual wd rfl h1 p3
    rw [ite_eq_right (mt (mod 2).mp d2), ite_eq_right d2]
    exact headed_textual wd b1 h2 p4
  rw [ite_eq_right (mt ct.mp c2), ite_eq_right c2]
  by_cases c3 : sort.toNat = 0x20
  · rw [ite_eq_left ((eqs 0x20).mpr c3), ite_eq_left c3]
    exact headed_leave rfl rfl h1 rfl p3 rfl p3 rfl rfl
  rw [ite_eq_right (mt (eqs 0x20).mp c3), ite_eq_right c3]
  by_cases c4 : sort.toNat = 0x21
  · rw [ite_eq_left ((eqs 0x21).mpr c4), ite_eq_left c4]
    exact headed_leave rfl rfl rfl h1 p3 rfl p3 rfl rfl
  rw [ite_eq_right (mt (eqs 0x21).mp c4), ite_eq_right c4]
  by_cases c5 : sort.toNat = 0x22
  · rw [ite_eq_left ((eqs 0x22).mpr c5), ite_eq_left c5]
    exact headed_leave rfl rfl rfl b1 p2 rfl p2 rfl rfl
  rw [ite_eq_right (mt (eqs 0x22).mp c5), ite_eq_right c5]
  by_cases c6 : sort.toNat = 0x30
  · rw [ite_eq_left ((eqs 0x30).mpr c6), ite_eq_left c6, ← b2]
    exact headed_extended t hp (by decide) (by rw [b2]; have := little_lt t.view 1 (place.toNat + 2); omega)
  rw [ite_eq_right (mt (eqs 0x30).mp c6), ite_eq_right c6]
  by_cases c7 : sort.toNat = 0x31
  · rw [ite_eq_left ((eqs 0x31).mpr c7), ite_eq_left c7, ← h2]
    exact headed_extended t hp (by decide) (by rw [h2]; have := little_lt t.view 2 (place.toNat + 2); omega)
  rw [ite_eq_right (mt (eqs 0x31).mp c7), ite_eq_right c7]
  by_cases c8 : sort.toNat = 0x32
  · rw [ite_eq_left ((eqs 0x32).mpr c8), ite_eq_left c8, ← l2]
    exact headed_extended t hp (by decide) (by rw [l2]; have := little_lt t.view 4 (place.toNat + 2); omega)
  rw [ite_eq_right (mt (eqs 0x32).mp c8), ite_eq_right c8]
  exact headed_kind rfl (by decide)

/-! ## What is true of any head -/

/-- The parts of a block that is not wrong and not the end. -/
structure Sane (c : Block) (stop place : Nat) : Prop where
  /-- Its texts start after it does. -/
  starts : place < c.start ∧ c.start < place + 2 ^ 32 + 15
  /-- They end before what is read ends. -/
  limit : c.many ≠ 0 → c.limit ≤ stop
  /-- The place is no larger than that anyway. -/
  low : c.limit ≤ stop
  /-- A unit has one byte or two. -/
  wide : c.wide = 1 ∨ c.wide = 2
  /-- It has at most as many numbers as 16 bits can say. -/
  count : c.count < 65536
  /-- And as many texts. -/
  many : c.many < 65536
  /-- The number of a font is a byte. -/
  font : c.font < 256
  /-- The next block starts later. -/
  next : c.kind = 2 ∨ place < c.next ∧ c.next < place + 2 ^ 32
  /-- Its texts are not in the next block. -/
  within : c.kind = 2 ∨ c.many = 0 ∧ c.start ≤ c.next ∨ c.many = 1 ∧ c.limit = c.next
  /-- A block of texts has a number for each. -/
  each : c.kind = 2 → c.many = c.count ∧ c.start = c.from_ ∧ c.limit = stop
  /-- A number that another string is named by has 16 bits. -/
  same : c.kind = 3 → c.from_ < 65536
  /-- A font has its size and its style before its name. -/
  form : c.kind = 5 → c.start = c.from_ + 6 ∧ c.many = 1 ∧ c.wide = 2 ∧ c.limit ≤ stop ∧ c.count = 0 ∧
    place < c.from_
  /-- There is no other kind. -/
  kinds : c.kind ≤ 6

theorem extended_sane (b : Bytes) {stop place head length : Nat} (h0 : 0 < head) (hh : head ≤ 8)
    (hl : length < 2 ^ 32) (h : 2 ≤ (Spec.Hii.extended b stop place head length).kind) :
    Sane (Spec.Hii.extended b stop place head length) stop place := by
  unfold Spec.Hii.extended at h ⊢
  have := little_lt b 1 (place + head)
  split at h
  · exact absurd h (by decide)
  · rename_i c
    rw [ite_eq_right c]
    split
    all_goals constructor <;> (try dsimp only) <;> omega

theorem textual_sane {stop place wide font count start : Nat} (h1 : wide = 1 ∨ wide = 2) (h2 : font < 256)
    (h3 : count < 65536) (h4 : place < start ∧ start ≤ place + 15) :
    Sane (Spec.Hii.textual stop wide font count start) stop place := by
  unfold Spec.Hii.textual
  constructor <;> (try dsimp only) <;> omega

theorem head_sane (b : Bytes) {stop place : Nat} (h : 2 ≤ (Spec.Hii.head b stop place).kind) :
    Sane (Spec.Hii.head b stop place) stop place := by
  have b1 := little_lt b 1 (place + 1)
  have b2 := little_lt b 2 (place + 1)
  have b3 := little_lt b 2 (place + 2)
  have b4 := little_lt b 1 (place + 2)
  have b5 := little_lt b 4 (place + 2)
  have wd : ∀ s : Nat, (if s < 0x14 then 1 else 2) = 1 ∨ (if s < 0x14 then 1 else 2) = 2 := fun s => by
    split
    · exact .inl rfl
    · exact .inr rfl
  generalize hc : Spec.Hii.head b stop place = c at h
  unfold Spec.Hii.head at hc
  dsimp only at hc
  repeat' split at hc
  all_goals subst hc
  all_goals first
    | exact absurd h (by decide)
    | exact extended_sane b (by decide) (by decide) (by omega) h
    | exact textual_sane (by first | exact .inl rfl | exact .inr rfl | exact wd _) (by omega) (by omega) (by omega)
    | (constructor <;> (try dsimp only) <;> omega)

/-! ## A whole block -/

/-- What is true of a block that can be read. -/
structure Sound (c : Block) (stop place : Nat) : Prop where
  /-- It ends later than it starts, and before what is read ends. -/
  next : place < c.next ∧ c.next ≤ stop
  /-- All but that is as its head says. -/
  head : ∃ h : Block, Sane h stop place ∧ c = { h with next := c.next } ∧ (h.kind ≠ 2 → h.next = c.next)

theorem block_eq (b : Bytes) (stop place : Nat) : Spec.Hii.block b stop place =
    if (Spec.Hii.head b stop place).kind < 2 then Spec.Hii.head b stop place
    else match Spec.Hii.after b (Spec.Hii.head b stop place).limit (Spec.Hii.head b stop place).wide 0
        (Spec.Hii.head b stop place).many (Spec.Hii.head b stop place).start with
      | none => wrong
      | some e =>
        if stop < (if (Spec.Hii.head b stop place).kind = 2 then e else (Spec.Hii.head b stop place).next)
        then wrong
        else { Spec.Hii.head b stop place with
          next := if (Spec.Hii.head b stop place).kind = 2 then e else (Spec.Hii.head b stop place).next } := rfl

/-- What reading a block leaves. -/
structure Blocked (m m' : Mem w) (stop place : Nat) (c : Block) : Prop where
  /-- Words 11 to 21 are its own. -/
  keeps : ∀ j, j < 11 ∨ 21 < j → m'.read j = m.read j
  /-- The block. -/
  holds : Holds m' c
  /-- It makes no more rounds than the block has bytes. -/
  rounds : if c.kind < 2 then m'.rounds ≤ m.rounds + (stop - place) + 2
    else m'.rounds + place ≤ m.rounds + c.next
  /-- What a good one is like. -/
  sound : 2 ≤ c.kind → Sound c stop place

theorem holds_wrong : Holds (put m 11 0) wrong :=
  (headed_kind (m := m) (k := 0) (c := wrong) rfl (by decide)).holds

theorem block_did (t : Input n) {stop place : UInt64} (hs : stop.toNat < 2 ^ 33) (hp : place.toNat < 2 ^ 33) :
    Blocked m (block t stop place m) stop.toNat place.toNat
      (Spec.Hii.block t.view stop.toNat place.toNat) := by
  obtain ⟨k, rs, hd⟩ := head_did (m := m) t (stop := stop) hp
  have sane := head_sane t.view (stop := stop.toNat) (place := place.toNat)
  rw [block_eq]
  unfold block
  dsimp only
  generalize head t stop place m = m1 at k rs hd
  generalize Spec.Hii.head t.view stop.toNat place.toNat = h at hd sane
  have rw11 : ∀ i (hi : i.toNat < 32), word m1 i hi = m1.read i.toNat := fun i hi => Mem.word_eq ..
  simp only [rw11, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have c1 : m1.read 11 < 2 ↔ h.kind < 2 := by rw [UInt64.lt_iff_toNat_lt, hd.kind]; exact Iff.rfl
  by_cases d : h.kind < 2
  · rw [ite_eq_left (c1.mpr d), ite_eq_left d]
    exact ⟨fun j hj => k j (by omega), hd, by rw [ite_eq_left d]; omega, fun g => absurd g (by omega)⟩
  rw [ite_eq_right (mt c1.mp d), ite_eq_right d]
  have sane := sane (by omega)
  obtain ⟨r12, r13, r14, r15, r16, r17, r18, r19⟩ := hd.rest (by omega)
  have a1 := sane.starts
  have a2 := sane.limit
  have a3 := sane.next
  have a4 := sane.within
  have wd : m1.read 19 = 1 ∨ m1.read 19 = 2 := by
    rw [eq_nat, eq_nat (a := m1.read 19) (b := 2), r19]; exact sane.wide
  have lim : (m1.read 18).toNat < 2 ^ 35 := by rw [r18]; have := sane.low; omega
  obtain ⟨ak, ar⟩ := after_did (m := m1) t (also := 0) (count := m1.read 16) wd lim
    (place := m1.read 17) (by omega)
  rw [r16, r17, r18, r19, UInt64.toNat_zero] at ar
  generalize after t (m1.read 18) (m1.read 19) 0 (m1.read 16) (m1.read 17) m1 = m2 at ak ar
  unfold close
  dsimp only
  have rw2 : ∀ i (hi : i.toNat < 32), word m2 i hi = m2.read i.toNat := fun i hi => Mem.word_eq ..
  simp only [rw2, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [ak 11 (by decide) (by decide), ak 15 (by decide) (by decide)]
  have keeps : ∀ j, j < 11 ∨ 21 < j → m2.read j = m.read j := fun j hj =>
    (ak j (by omega) (by omega)).trans (k j (by omega))
  have fails : m2.rounds ≤ m.rounds + (stop.toNat - place.toNat) + 2 →
      Blocked m (put m2 11 0) stop.toNat place.toNat wrong := fun r =>
    ⟨fun j hj => by rw [Mem.read_put]; exact (ite_eq_right (by simp; omega)).trans (keeps j hj),
      holds_wrong, r, fun g => absurd g (by decide)⟩
  generalize hT : Spec.Hii.after t.view h.limit h.wide 0 h.many h.start = T at ar
  cases T with
  | none =>
    dsimp only at ar ⊢
    rw [ite_eq_left ar.1]
    refine fails ?_
    have : h.many ≠ 0 := by
      intro z
      unfold Spec.Hii.after at hT
      rw [z, texts_succ, ite_eq_left rfl] at hT; cases hT
    have := a2 this
    omega
  | some e =>
    dsimp only at ar ⊢
    obtain ⟨e1, e2, e3, e4⟩ := ar
    obtain ⟨-, some1, some2⟩ := texts_some hT
    have ne : ¬ m2.read 21 = 0 := by rw [eq_nat, e1]; exact Nat.ne_of_gt (by rw [UInt64.toNat_zero]; omega)
    rw [ite_eq_right ne]
    have k2 : m1.read 11 = 2 ↔ h.kind = 2 := by rw [eq_nat, hd.kind]; exact Iff.rfl
    have nx : (if m1.read 11 = 2 then m2.read 21 else m1.read 15).toNat = if h.kind = 2 then e else h.next := by
      by_cases g : h.kind = 2
      · rw [ite_eq_left (k2.mpr g), ite_eq_left g, e1]
      · rw [ite_eq_right (mt k2.mp g), ite_eq_right g, r15]
    generalize (if m1.read 11 = 2 then m2.read 21 else m1.read 15) = next at nx
    have big : place.toNat < next.toNat ∧ m2.rounds + place.toNat ≤ m.rounds + next.toNat ∧
        (h.kind ≠ 2 → next.toNat = h.next) := by
      rw [nx]
      by_cases g : h.kind = 2
      · rw [ite_eq_left g]; exact ⟨by omega, by omega, fun g' => absurd g g'⟩
      · rw [ite_eq_right g]; exact ⟨by omega, by omega, fun _ => rfl⟩
    have small : m2.rounds ≤ m.rounds + (stop.toNat - place.toNat) + 2 := by
      by_cases z : h.many = 0
      · have : e = h.start := by
          unfold Spec.Hii.after at hT
          rw [z, texts_succ, ite_eq_left rfl] at hT; cases hT; rfl
        omega
      · have := a2 z; omega
    rw [← nx]
    by_cases g : stop.toNat < next.toNat
    · rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr g), ite_eq_left g]
      exact fails small
    · rw [ite_eq_right (mt UInt64.lt_iff_toNat_lt.mp g), ite_eq_right g]
      refine ⟨fun j hj => ?_, ⟨?_, fun _ => ?_⟩, ?_, fun _ => ?_⟩
      · rw [Mem.read_put]; exact (ite_eq_right (by simp; omega)).trans (keeps j hj)
      · rw [Mem.read_put]
        exact ((congrArg UInt64.toNat (ite_eq_right (by decide))).trans
          (congrArg UInt64.toNat (ak 11 (by decide) (by decide)))).trans hd.kind
      · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
        rw [ak 12 (by decide) (by decide), ak 13 (by decide) (by decide), ak 14 (by decide) (by decide),
          ak 16 (by decide) (by decide), ak 17 (by decide) (by decide), ak 18 (by decide) (by decide),
          ak 19 (by decide) (by decide)]
        exact ⟨r12, r13, r14, trivial, r16, r17, r18, r19⟩
      · dsimp only
        rw [ite_eq_right d, Mem.rounds_put]; exact big.2.1
      · exact ⟨⟨big.1, by dsimp only; omega⟩, h, sane, rfl, fun g => (big.2.2 g).symm⟩

end LeanBoot.Core.Hii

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

/-!
# Keyboard layouts, packages and lists
-/

namespace LeanBoot.Core.Hii

open Mem (word put)
open LeanBoot.Spec.Hii (Package layouts tiled seek)

variable {n w : UInt64} {m : Mem w}

/-! ## Keyboard layouts -/

theorem layout_eq (t : Input n) {stop place : UInt64} (hp : place.toNat < 2 ^ 34) :
    Spec.Hii.layout t.view stop.toNat place.toNat =
      (if layout t stop place = true then some (place + t.half place).toNat else none) ∧
    (layout t stop place = true → place.toNat + 23 ≤ (place + t.half place).toNat ∧
      (place + t.half place).toNat ≤ stop.toNat) := by
  have h := half_eq t place (by omega)
  have lt := little_lt t.view 2 place.toNat
  have p2 : (place + 2).toNat = place.toNat + 2 :=
    plus (by simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
  have pl : (place + t.half place).toNat = place.toNat + t.view.little place.toNat 2 := by
    rw [plus (by omega), h]
  have c : layout t stop place = true ↔ ¬ (stop.toNat < place.toNat + 2 ∨ t.view.little place.toNat 2 < 23 ∨
      stop.toNat < place.toNat + t.view.little place.toNat 2) := by
    unfold layout
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt,
      p2, pl, h, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, not_or, and_assoc]
  unfold Spec.Hii.layout
  rw [pl]
  by_cases d : stop.toNat < place.toNat + 2 ∨ t.view.little place.toNat 2 < 23 ∨
      stop.toNat < place.toNat + t.view.little place.toNat 2
  · exact ⟨(ite_eq_left d).trans (ite_eq_right (mt c.mp (not_not_intro d))).symm, fun g => absurd d (c.mp g)⟩
  · exact ⟨(ite_eq_right d).trans (ite_eq_left (c.mpr d)).symm, fun _ => by omega⟩

/-- Whether something can be read, as word 27 says it. -/
structure Checked (m m' : Mem w) (p stop : Nat) (good : Bool) : Prop where
  /-- It leaves the words of the answer alone. -/
  keeps : ∀ j, j < 11 ∨ 30 < j → m'.read j = m.read j
  /-- The answer. -/
  right : m'.read 27 = if good then 1 else 0
  /-- It makes at most two rounds for each byte. -/
  rounds : m'.rounds ≤ m.rounds + 2 * (stop - p) + 7

theorem layouts_succ (b : Bytes) (stop count place : Nat) : layouts b stop (count + 1) place =
    match Spec.Hii.layout b stop place with
    | none => false
    | some next => layouts b stop count next := rfl

theorem keyboard_did (t : Input n) {p stop : UInt64} (hs : stop.toNat < 2 ^ 33) (hp : p.toNat < 2 ^ 32) :
    Checked m (keyboard t p stop m) p.toNat stop.toNat (Spec.Hii.keyboard t.view p.toNat stop.toNat) := by
  have p4 : (p + 4).toNat = p.toNat + 4 :=
    plus (by simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
  have p6 : (p + 6).toNat = p.toNat + 6 :=
    plus (by simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
  have h4 : (t.half (p + 4)).toNat = t.view.little (p.toNat + 4) 2 := by
    rw [half_eq t _ (by rw [p4]; omega), p4]
  have lt := little_lt t.view 2 (p.toNat + 4)
  unfold keyboard Spec.Hii.keyboard
  dsimp only
  rw [← h4] at lt ⊢
  rw [← p6]
  generalize t.half (p + 4) = count at lt
  generalize p + 6 = from_ at p6
  have c1 : stop < from_ ↔ ¬ from_.toNat ≤ stop.toNat := by rw [UInt64.lt_iff_toNat_lt]; omega
  by_cases d1 : from_.toNat ≤ stop.toNat
  case neg =>
    rw [ite_eq_left (c1.mpr d1), decide_eq_false (fun g => d1 g.1)]
    exact ⟨fun j hj => read_other (by simp; omega), read_same, by rw [Mem.rounds_put]; omega⟩
  rw [ite_eq_right (fun g => c1.mp g d1)]
  have cm : (count + 1).toNat = count.toNat + 1 := plus (by rw [UInt64.toNat_one]; omega)
  generalize hT : layouts t.view stop.toNat count.toNat from_.toNat = T
  rw [show decide (from_.toNat ≤ stop.toNat ∧ T = true) = T by
    cases T
    · exact decide_eq_false (fun g => absurd g.2 (by decide))
    · exact decide_eq_true ⟨d1, rfl⟩]
  refine loop_rule (P := fun left x m' => (∀ j, j < 11 ∨ 30 < j → m'.read j = m.read j) ∧ m'.read 27 = 0 ∧
      left = x.toNat + 1 ∧ p.toNat + 6 ≤ (m'.read 30).toNat ∧ (m'.read 30).toNat ≤ stop.toNat ∧
      m'.rounds + p.toNat ≤ m.rounds + (m'.read 30).toNat ∧
      layouts t.view stop.toNat x.toNat (m'.read 30).toNat = T)
    (Q := fun m' => Checked m m' p.toNat stop.toNat T) ?_ ?_ ?_
  · rintro left x m' ⟨k, z, l, h1, h2, h3, e⟩
    simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Mem.read_tick]
    have xz : x = 0 ↔ x.toNat = 0 := eq_nat
    by_cases d : x.toNat = 0
    · rw [ite_eq_left (xz.mpr d)]
      rw [d] at e
      have e : true = T := e
      subst e
      refine ⟨fun j hj => (read_other (by simp; omega)).trans (k j hj), read_same, ?_⟩
      rw [Mem.rounds_put, Mem.rounds_tick]; omega
    rw [ite_eq_right (mt xz.mp d)]
    have less : (x - 1).toNat = x.toNat - 1 := pred rfl (by omega)
    rw [show x.toNat = (x - 1).toNat + 1 by omega, layouts_succ] at e
    obtain ⟨g1, g2⟩ := layout_eq t (stop := stop) (place := m'.read 30) (by omega)
    rw [g1] at e
    by_cases d3 : layout t stop (m'.read 30) = true
    · rw [ite_eq_left d3]
      rw [ite_eq_left d3] at e
      obtain ⟨g3, g4⟩ := g2 d3
      have a30 : ∀ v, (put m'.tick 30 v).read 30 = v := fun v => read_same
      refine ⟨fun j hj => (read_other (by simp; omega)).trans (k j hj), (read_other (by decide)).trans z,
        by omega, ?_, ?_, ?_, ?_⟩
      · rw [a30]; omega
      · rw [a30]; exact g4
      · rw [a30, Mem.rounds_put, Mem.rounds_tick]; omega
      · rw [a30]; exact e
    · rw [ite_eq_right d3]
      rw [ite_eq_right d3] at e
      have e : false = T := e
      subst e
      exact ⟨k, z, by rw [Mem.rounds_tick]; omega⟩
  · rintro x m' ⟨-, -, l, -⟩
    exact absurd l (by omega)
  · have a30 : (put (put m 27 0) 30 from_).read 30 = from_ := read_same
    refine ⟨fun j hj => ?_, ?_, cm, ?_, ?_, ?_, ?_⟩
    · rw [read_other (by simp; omega), read_other (by simp; omega)]
    · rw [read_other (by decide)]; exact read_same
    · rw [a30]; omega
    · rw [a30]; exact d1
    · rw [a30, Mem.rounds_put, Mem.rounds_put]; omega
    · rw [a30]; exact hT

/-! ## Packages -/

theorem length_eq (t : Input n) {place : UInt64} (hp : place.toNat < 2 ^ 34) :
    (length t place).toNat = t.view.little place.toNat 3 := by
  have p2 : (place + 2).toNat = place.toNat + 2 :=
    plus (by simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
  unfold length
  have h := half_eq t place (by omega)
  have a := at_little t (place + 2)
  rw [p2] at a
  have l1 := little_lt t.view 2 place.toNat
  have l2 := little_lt t.view 1 (place.toNat + 2)
  have e : t.view.little place.toNat 3 = t.view.little place.toNat 2 + t.view.little (place.toNat + 2) 1 * 65536 := by
    simp only [Bytes.little, Nat.add_assoc, Nat.reduceAdd]; omega
  have x : (t.at (place + 2) * 65536).toNat = t.view.little (place.toNat + 2) 1 * 65536 := by
    rw [UInt64.toNat_mul, a]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  rw [plus (by omega), h, x, e]

theorem package_eq (t : Input n) {place : UInt64} (hp : place.toNat < 2 ^ 33) :
    Spec.Hii.package t.view place.toNat = (if package t place = true then
        some ⟨(t.at (place + 3)).toNat, (place + length t place).toNat⟩ else none) ∧
    (package t place = true → place.toNat + 4 ≤ (place + length t place).toNat ∧
      (place + length t place).toNat ≤ n.toNat) := by
  have h := length_eq t (place := place) (by omega)
  have lt := little_lt t.view 3 place.toNat
  have p3 : (place + 3).toNat = place.toNat + 3 :=
    plus (by simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
  have p4 : (place + 4).toNat = place.toNat + 4 :=
    plus (by simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
  have a := at_little t (place + 3)
  rw [p3] at a
  have pl : (place + length t place).toNat = place.toNat + t.view.little place.toNat 3 := by
    rw [plus (by omega), h]
  have c : package t place = true ↔ ¬ (n.toNat < place.toNat + 4 ∨ t.view.little place.toNat 3 < 4 ∨
      n.toNat < place.toNat + t.view.little place.toNat 3 ∨
      t.view.little (place.toNat + 3) 1 = 1 ∧ t.view.little place.toNat 3 < 20) := by
    unfold package
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      UInt64.lt_iff_toNat_lt, eq_nat (a := t.at _), p4, pl, h, a, UInt64.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod, not_or, and_assoc, Classical.not_and_iff_not_or_not]
  unfold Spec.Hii.package
  dsimp only
  rw [show t.view.size = n.toNat from rfl, pl, a]
  by_cases d : n.toNat < place.toNat + 4 ∨ t.view.little place.toNat 3 < 4 ∨
      n.toNat < place.toNat + t.view.little place.toNat 3 ∨
      t.view.little (place.toNat + 3) 1 = 1 ∧ t.view.little place.toNat 3 < 20
  · exact ⟨(ite_eq_left d).trans (ite_eq_right (mt c.mp (not_not_intro d))).symm, fun g => absurd d (c.mp g)⟩
  · exact ⟨(ite_eq_right d).trans (ite_eq_left (c.mpr d)).symm, fun _ => by omega⟩

theorem readable_did (t : Input n) {kind p stop : UInt64} (hs : stop.toNat < 2 ^ 33) (hp : p.toNat < 2 ^ 32) :
    Checked m (readable t kind p stop m) p.toNat stop.toNat
      (Spec.Hii.readable t.view kind.toNat p.toNat stop.toNat) := by
  have eqs : ∀ k : UInt64, kind = k ↔ kind.toNat = k.toNat := fun _ => eq_nat
  unfold readable Spec.Hii.readable
  by_cases c0 : kind.toNat = 0
  · rw [ite_eq_left ((eqs 0).mpr c0), ite_eq_left c0]
    exact ⟨fun j hj => read_other (by simp; omega), read_same, by rw [Mem.rounds_put]; omega⟩
  rw [ite_eq_right (mt (eqs 0).mp c0), ite_eq_right c0]
  by_cases c4 : kind.toNat = 4
  · rw [ite_eq_left ((eqs 4).mpr c4), ite_eq_left c4]
    obtain ⟨k, r, s⟩ := strings_did (m := m) t (p := p) (stop := stop) hs hp
    refine ⟨fun j hj => k j (by omega), ?_, s⟩
    generalize Spec.Hii.strings t.view p.toNat stop.toNat = S at r
    cases S with
    | none => exact r
    | some s => exact r.1
  rw [ite_eq_right (mt (eqs 4).mp c4), ite_eq_right c4]
  by_cases c9 : kind.toNat = 9
  · rw [ite_eq_left ((eqs 9).mpr c9), ite_eq_left c9]
    exact keyboard_did t hs hp
  rw [ite_eq_right (mt (eqs 9).mp c9), ite_eq_right c9]
  exact ⟨fun j hj => read_other (by simp; omega), read_same, by rw [Mem.rounds_put]; omega⟩

/-! ## Lists -/

theorem tiled_succ (b : Bytes) (turns place : Nat) : tiled b (turns + 1) place =
    match Spec.Hii.package b place with
    | none => false
    | some f =>
      if f.kind = 0xdf then decide (f.next = b.size)
      else if Spec.Hii.readable b f.kind place f.next then tiled b turns f.next
      else false := rfl

theorem turns4 (n : UInt64) : (n / 4 + 1).toNat = n.toNat / 4 + 1 := by
  have := n.toNat_lt
  simp only [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem good_did (t : Input n) (hn : n.toNat < 2 ^ 32) :
    (good t m).read 0 = (if Spec.Hii.good t.view then 1 else 0) ∧
      (good t m).rounds ≤ m.rounds + 5 * n.toNat + 16 := by
  have w16 : (t.word 16).toNat = t.view.little 16 4 := word_eq t _ (by decide)
  unfold good Spec.Hii.good
  dsimp only
  rw [← w16, show t.view.size = n.toNat from rfl]
  have c1 : t.word 16 = n ↔ (t.word 16).toNat = n.toNat := eq_nat
  by_cases d1 : (t.word 16).toNat = n.toNat
  case neg =>
    rw [ite_eq_right (mt c1.mp d1), decide_eq_false (fun g => d1 g.1)]
    exact ⟨read_same, by rw [Mem.rounds_put]; omega⟩
  rw [ite_eq_left (c1.mpr d1)]
  generalize hT : tiled t.view (n.toNat / 4 + 1) 20 = T
  rw [show decide ((t.word 16).toNat = n.toNat ∧ T = true) = T by
    cases T
    · exact decide_eq_false (fun g => absurd g.2 (by decide))
    · exact decide_eq_true ⟨d1, rfl⟩]
  rw [← turns4] at hT
  refine loop_rule (P := fun left x m' => m'.read 0 = 0 ∧ 20 ≤ x.toNat ∧ (x.toNat ≤ 20 ∨ x.toNat ≤ n.toNat) ∧
      m'.rounds + 5 * 20 ≤ m.rounds + 5 * x.toNat ∧ tiled t.view left x.toNat = T)
    (Q := fun m' => m'.read 0 = (if T then 1 else 0) ∧ m'.rounds ≤ m.rounds + 5 * n.toNat + 16) ?_ ?_ ?_
  · rintro left x m' ⟨z, h1, h2, h3, e⟩
    rw [tiled_succ] at e
    obtain ⟨g1, g2⟩ := package_eq t (place := x) (by omega)
    rw [g1] at e
    by_cases d : package t x = true
    case neg =>
      rw [ite_eq_right d]
      rw [ite_eq_right d] at e
      have e : false = T := e
      subst e
      exact ⟨z, by rw [Mem.rounds_tick]; omega⟩
    rw [ite_eq_left d]
    rw [ite_eq_left d] at e
    obtain ⟨g3, g4⟩ := g2 d
    dsimp only at e ⊢
    rw [show t.view.size = n.toNat from rfl] at e
    generalize t.at (x + 3) = kind at e
    generalize x + length t x = next at e g3 g4
    have c2 : kind = 0xdf ↔ kind.toNat = 0xdf := eq_nat
    have c3 : next = n ↔ next.toNat = n.toNat := eq_nat
    by_cases d2 : kind.toNat = 0xdf
    · rw [ite_eq_left (c2.mpr d2)]
      rw [ite_eq_left d2] at e
      refine ⟨read_same.trans ?_, by rw [Mem.rounds_put, Mem.rounds_tick]; omega⟩
      subst e
      by_cases d3 : next.toNat = n.toNat
      · rw [ite_eq_left (c3.mpr d3), ite_eq_left (decide_eq_true d3)]
      · rw [ite_eq_right (mt c3.mp d3), ite_eq_right (by rw [decide_eq_false d3]; decide)]
    rw [ite_eq_right (mt c2.mp d2)]
    rw [ite_eq_right d2] at e
    obtain ⟨k, r, s⟩ := readable_did (m := m'.tick) t (kind := kind) (p := x) (stop := next) (by omega) (by omega)
    rw [Mem.rounds_tick] at s
    generalize readable t kind x next m'.tick = m1 at k r s
    simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have z1 : m1.read 0 = 0 := (k 0 (by decide)).trans z
    rw [r]
    generalize Spec.Hii.readable t.view kind.toNat x.toNat next.toNat = R at e
    cases R with
    | true => exact ⟨z1, by omega, by omega, by omega, e⟩
    | false =>
      have e : false = T := e
      subst e
      exact ⟨z1, by omega⟩
  · rintro x m' ⟨z, h1, h2, h3, e⟩
    have e : false = T := e
    subst e
    exact ⟨z, by omega⟩
  · exact ⟨read_same, Nat.le_refl _, .inl (Nat.le_refl _), Nat.le_refl _, hT⟩

theorem seek_succ (b : Bytes) (kind low high turns place : Nat) : seek b kind low high (turns + 1) place =
    match Spec.Hii.package b place with
    | none => none
    | some f =>
      if f.kind = 0xdf then none
      else if f.kind = kind ∧ (kind = 1 → b.little (place + 4) 8 = low ∧ b.little (place + 12) 8 = high) then
        some place
      else seek b kind low high turns f.next := rfl

theorem long_did (t : Input n) {a b : UInt64} {p : Nat} (ha : a.toNat = p) (hb : b.toNat = p + 4)
    (hp : p < 2 ^ 34) : (t.word a + t.word b * 0x100000000).toNat = t.view.little p 8 := by
  have h0 := word_eq t a (by omega)
  have h1 := word_eq t b (by omega)
  rw [ha] at h0
  rw [hb] at h1
  have l0 := little_lt t.view 4 p
  have l1 := little_lt t.view 4 (p + 4)
  have e : t.view.little p 8 = t.view.little p 4 + t.view.little (p + 4) 4 * 4294967296 := by
    simp only [Bytes.little, Nat.add_assoc, Nat.reduceAdd]; omega
  rw [UInt64.toNat_add, UInt64.toNat_mul, h0, h1, e]
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem has_eq (t : Input n) {kind low high place : UInt64} (hp : place.toNat < 2 ^ 33) :
    has t kind low high place = true ↔ (t.at (place + 3)).toNat = kind.toNat ∧ (kind.toNat = 1 →
      t.view.little (place.toNat + 4) 8 = low.toNat ∧ t.view.little (place.toNat + 12) 8 = high.toNat) := by
  have small : ∀ k : UInt64, k.toNat < 32 → (place + k).toNat = place.toNat + k.toNat :=
    fun k h => plus (by omega)
  have l := long_did t (small 4 (by decide)) (small 8 (by decide)) (by
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
  have h := long_did t (small 12 (by decide)) (small 16 (by decide)) (by
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
  unfold has
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq]
  rw [eq_nat, eq_nat (a := kind), eq_nat (b := low), eq_nat (b := high), l, h]
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  exact and_congr_right fun _ => ⟨fun g k => g.resolve_left (not_not_intro k), fun g => by
    by_cases k : kind.toNat = 1
    · exact .inr (g k)
    · exact .inl k⟩

/-- What looking for a package leaves. -/
structure Sought (m m' : Mem w) (n : Nat) (P : Option Nat) : Prop where
  /-- The answer. -/
  right : match P with
    | none => m'.read 0 = 0
    | some p => m'.read 0 = 1 ∧ (m'.read 1).toNat = p
  /-- It makes a round for each package. -/
  rounds : m'.rounds ≤ m.rounds + n / 4 + 1

theorem typed_did (t : Input n) {kind low high place : UInt64} (hn : n.toNat < 2 ^ 32) (hp : place.toNat ≤ n.toNat) :
    Sought m (typed t kind low high place m) n.toNat
      (Spec.Hii.typed t.view kind.toNat low.toNat high.toNat place.toNat) := by
  unfold typed Spec.Hii.typed
  rw [show t.view.size = n.toNat from rfl, ← turns4]
  have top := turns4 n
  generalize n / 4 + 1 = most at top
  generalize hT : seek t.view kind.toNat low.toNat high.toNat most.toNat place.toNat = T
  refine loop_rule (P := fun left x m' => m'.read 0 = 0 ∧ x.toNat ≤ n.toNat ∧
      m'.rounds + left = m.rounds + most.toNat ∧
      seek t.view kind.toNat low.toNat high.toNat left x.toNat = T)
    (Q := fun m' => Sought m m' n.toNat T) ?_ ?_ ?_
  · rintro left x m' ⟨z, h1, h2, e⟩
    rw [seek_succ] at e
    obtain ⟨g1, g2⟩ := package_eq t (place := x) (by omega)
    rw [g1] at e
    by_cases d : package t x = true
    case neg =>
      rw [ite_eq_right d]
      rw [ite_eq_right d] at e
      have e : none = T := e
      subst e
      exact ⟨z, by rw [Mem.rounds_tick]; omega⟩
    rw [ite_eq_left d]
    rw [ite_eq_left d] at e
    obtain ⟨g3, g4⟩ := g2 d
    dsimp only at e
    have c2 : t.at (x + 3) = 0xdf ↔ (t.at (x + 3)).toNat = 0xdf := eq_nat
    by_cases d2 : (t.at (x + 3)).toNat = 0xdf
    · rw [ite_eq_left (c2.mpr d2)]
      rw [ite_eq_left d2] at e
      subst e
      exact ⟨z, by rw [Mem.rounds_tick]; omega⟩
    rw [ite_eq_right (mt c2.mp d2)]
    rw [ite_eq_right d2] at e
    have c3 := has_eq t (kind := kind) (low := low) (high := high) (place := x) (by omega)
    by_cases d3 : has t kind low high x = true
    · rw [ite_eq_left d3]
      rw [ite_eq_left (c3.mp d3)] at e
      subst e
      refine ⟨⟨(read_other (by decide)).trans read_same, congrArg UInt64.toNat read_same⟩, ?_⟩
      rw [Mem.rounds_put, Mem.rounds_put, Mem.rounds_tick]; omega
    · rw [ite_eq_right d3]
      rw [ite_eq_right (mt c3.mpr d3)] at e
      exact ⟨z, g4, by rw [Mem.rounds_tick]; omega, e⟩
  · rintro x m' ⟨z, h1, h2, e⟩
    have e : none = T := e
    subst e
    exact ⟨z, by omega⟩
  · exact ⟨read_same, hp, rfl, hT⟩

end LeanBoot.Core.Hii

/-!
# Packages of strings: a number, a string and a font
-/

namespace LeanBoot.Core.Hii

open Mem (word put)
open LeanBoot.Spec.Hii (Block Walk walk Named Text follow)

variable {n w : UInt64} {m : Mem w}

/-- Words 0 to 10 say what a number stands for. -/
structure Tells (m : Mem w) (a : Named) : Prop where
  /-- There is an answer. -/
  there : m.read 0 = 1
  /-- The block. -/
  block : (m.read 1).toNat = a.place ∧ (m.read 2).toNat = a.first ∧ (m.read 3).toNat = a.found.kind ∧
    (m.read 4).toNat = a.found.font ∧ (m.read 5).toNat = a.found.from_ ∧
    (m.read 6).toNat = a.found.count ∧ (m.read 7).toNat = a.found.next ∧
    (m.read 8).toNat = a.found.wide
  /-- The text. -/
  text : (m.read 9).toNat = a.start ∧ (m.read 10).toNat = a.end_

/-- What looking for a number leaves. -/
structure Looked (m m' : Mem w) (n : Nat) (A : Option Named) : Prop where
  /-- Words 0 to 25 are its own. -/
  keeps : ∀ j, 25 < j → m'.read j = m.read j
  /-- The answer. -/
  right : match A with
    | none => m'.read 0 = 0
    | some a => Tells m' a
  /-- It makes a few rounds for each byte. -/
  rounds : m'.rounds ≤ m.rounds + 4 * n + 7

theorem told_did {c : Block} {start end_ : UInt64} {place first s e : Nat} (h : Holds m c) (two : 2 ≤ c.kind)
    (h1 : (m.read 25).toNat = place) (h2 : (m.read 22).toNat = first) (h3 : start.toNat = s)
    (h4 : end_.toNat = e) :
    Tells (told start end_ m) ⟨place, first, c, s, e⟩ ∧ (∀ j, 25 < j → (told start end_ m).read j = m.read j) ∧
      (told start end_ m).rounds = m.rounds := by
  obtain ⟨r12, r13, r14, r15, r16, r17, r18, r19⟩ := h.rest two
  unfold told
  simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  refine ⟨⟨?_, ?_, ?_⟩, fun j hj => ?_, rfl⟩
  · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
  · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
    exact ⟨h1, h2, h.kind, r12, r13, r14, r15, r19⟩
  · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
    exact ⟨h3, h4⟩
  · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    repeat rw [ite_eq_right (by omega)]

theorem blocks_eq (t : Input n) : (t.word 8).toNat = Spec.Hii.blocks t.view 0 := by
  rw [word_eq t _ (by decide)]
  unfold Spec.Hii.blocks
  rw [Nat.zero_add]; rfl

theorem blocks_lt (t : Input n) : (t.word 8).toNat < 2 ^ 32 := by
  rw [word_eq t _ (by decide)]; exact little_lt _ 4 _

theorem named_did (t : Input n) {number : UInt64} (hn : n.toNat < 2 ^ 32) :
    Looked m (named t number m) n.toNat (Spec.Hii.named t.view number.toNat) := by
  have lt := blocks_lt t
  unfold named Spec.Hii.named
  dsimp only
  rw [← blocks_eq, show t.view.size = n.toNat from rfl]
  generalize t.word 8 = blocks at lt
  obtain ⟨ck, cr, cs, cf, cn⟩ := go_did (m := put m 0 0) t (stop := n) (number := number) (fonts := 0)
    (place := blocks) (by omega) (by omega)
  have fd := @walk_found t.view n.toNat number.toNat (0 : UInt64).toNat (n.toNat - blocks.toNat + 1) blocks.toNat 1 0
  rw [show walk t.view n.toNat number.toNat (0 : UInt64).toNat (n.toNat - blocks.toNat + 1) blocks.toNat 1 0 =
    Spec.Hii.go t.view n.toNat number.toNat (0 : UInt64).toNat blocks.toNat from rfl] at fd
  rw [Mem.rounds_put] at cn
  generalize go t n number 0 blocks (put m 0 0) = m1 at ck cr cs cf cn
  simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at cr cs cf fd ⊢
  generalize Spec.Hii.go t.view n.toNat number.toNat 0 blocks.toNat = W at cr cs cf fd
  have k0 : m1.read 0 = 0 := (ck 0 (by decide)).trans read_same
  have k1 : ∀ j, 25 < j → m1.read j = m.read j := fun j hj => by
    rw [ck j (by omega), read_other (by simp; omega)]
  have cond : m1.read 24 = 2 ↔ W.kind = 2 := by rw [eq_nat, cr]; exact Iff.rfl
  by_cases d1 : W.kind = 2
  case neg =>
    rw [ite_eq_right (mt cond.mp d1), ite_eq_right d1]
    exact ⟨k1, k0, by omega⟩
  rw [ite_eq_left (cond.mpr d1), ite_eq_left d1]
  obtain ⟨g1, g2, -⟩ := cs (by omega)
  obtain ⟨hd, two, so⟩ := cf d1
  have fd := (fd d1).2.2.resolve_left (fun g => absurd g.1 (by decide))
  have cond2 : m1.read 11 = 2 ↔ W.found.kind = 2 := by rw [eq_nat, hd.kind]; exact Iff.rfl
  by_cases d2 : W.found.kind = 2
  case neg =>
    rw [ite_eq_right (mt cond2.mp d2), ite_eq_right d2]
    obtain ⟨a, b, c⟩ := told_did (start := 0) (end_ := 0) hd two g1 g2 rfl rfl
    exact ⟨fun j hj => (b j hj).trans (k1 j hj), a, by omega⟩
  rw [ite_eq_left (cond2.mpr d2), ite_eq_left d2]
  obtain ⟨r12, r13, r14, r15, r16, r17, r18, r19⟩ := hd.rest two
  obtain ⟨st, wd, -⟩ := so.start
  have wd : m1.read 19 = 1 ∨ m1.read 19 = 2 := by
    rw [eq_nat, eq_nat (a := m1.read 19) (b := 2), r19]; exact wd
  have sub : (number - m1.read 22).toNat = number.toNat - W.first := by
    rw [UInt64.toNat_sub, g2]; have := number.toNat_lt; omega
  obtain ⟨ak, ar⟩ := after_did (m := m1) t (stop := n) (also := 0) (count := number - m1.read 22) wd
    (place := m1.read 17) (by omega) (by omega)
  rw [r17, r19, sub, show (0 : UInt64).toNat = 0 from rfl] at ar
  generalize after t n (m1.read 19) 0 (number - m1.read 22) (m1.read 17) m1 = m2 at ak ar
  generalize Spec.Hii.after t.view n.toNat W.found.wide 0 (number.toNat - W.first) W.found.start = A at ar
  cases A with
  | none =>
    dsimp only at ar ⊢
    rw [ite_eq_left ar.1]
    exact ⟨fun j hj => (ak j (by omega) (by omega)).trans (k1 j hj),
      (ak 0 (by decide) (by decide)).trans k0, by omega⟩
  | some s =>
  obtain ⟨e1, e2, e3, e4⟩ := ar
  dsimp only
  have z : ¬ m2.read 21 = 0 := by
    rw [eq_nat, e1]; have := (so.head); obtain ⟨_, sa, e, -⟩ := this
    have := sa.starts; rw [e] at e2; dsimp only at e2
    exact Nat.ne_of_gt (by rw [UInt64.toNat_zero]; omega)
  rw [ite_eq_right z]
  obtain ⟨bk, br⟩ := after_did (m := m2) t (stop := n) (also := 0) (count := 1) wd
    (place := m2.read 21) (by omega) (by omega)
  rw [e1, r19, show (0 : UInt64).toNat = 0 from rfl, show (1 : UInt64).toNat = 1 from rfl] at br
  generalize after t n (m1.read 19) 0 1 (m2.read 21) m2 = m3 at bk br
  have k3 : ∀ j, j ≠ 20 → j ≠ 21 → m3.read j = m1.read j := fun j a b => (bk j a b).trans (ak j a b)
  generalize hB : Spec.Hii.after t.view n.toNat W.found.wide 0 1 s = B at br
  cases B with
  | none =>
    dsimp only at br ⊢
    rw [ite_eq_left br.1]
    exact ⟨fun j hj => (k3 j (by omega) (by omega)).trans (k1 j hj),
      (k3 0 (by decide) (by decide)).trans k0, by omega⟩
  | some e =>
  obtain ⟨f1, f2, f3, f4⟩ := br
  have s2 := (texts_some hB).2.2 (by decide)
  have w1 : 0 < W.found.wide := by
    rcases so.start.2.1 with h | h <;> omega
  dsimp only
  rw [ite_eq_right (show ¬ m3.read 21 = 0 by
    rw [eq_nat, f1]; exact Nat.ne_of_gt (by rw [UInt64.toNat_zero]; omega))]
  obtain ⟨a, b, c⟩ := told_did (m := m3) (start := m2.read 21) (end_ := m3.read 21) (c := W.found)
    (place := W.place) (first := W.first)
    (hd.same fun j x y => (k3 j (by omega) (by omega))) two
    (by rw [k3 25 (by decide) (by decide)]; exact g1) (by rw [k3 22 (by decide) (by decide)]; exact g2) e1 f1
  exact ⟨fun j hj => (b j hj).trans ((k3 j (by omega) (by omega)).trans (k1 j hj)), a, by omega⟩

/-! ## The string of a number -/

/-- What looking for a string leaves. -/
structure Read (m m' : Mem w) (n : Nat) (T : Option Text) : Prop where
  /-- The answer. -/
  right : match T with
    | none => m'.read 27 = 0
    | some s => m'.read 27 = 1 ∧ (m'.read 8).toNat = s.wide ∧ (m'.read 4).toNat = s.font ∧
      (m'.read 9).toNat = s.start ∧ (m'.read 10).toNat = s.end_
  /-- It looks for 65,536 numbers at most. -/
  rounds : m'.rounds ≤ m.rounds + 0x10000 * (4 * n + 8)

theorem follow_succ (b : Bytes) (turns number : Nat) : follow b (turns + 1) number =
    match Spec.Hii.named b number with
    | none => none
    | some a =>
      if a.found.kind = 2 then some ⟨a.found.wide, a.found.font, a.start, a.end_⟩
      else if a.found.kind = 3 then follow b turns a.found.from_
      else none := rfl

theorem string_did (t : Input n) {number : UInt64} (hn : n.toNat < 2 ^ 32) :
    Read m (string t number m) n.toNat (Spec.Hii.string t.view number.toNat) := by
  unfold string Spec.Hii.string
  rw [show 65536 = (0x10000 : UInt64).toNat from rfl]
  have top : (0x10000 : UInt64).toNat = 0x10000 := rfl
  generalize (0x10000 : UInt64) = most at top
  generalize hT : follow t.view most.toNat number.toNat = T
  refine loop_rule (P := fun left x m' => left ≤ 0x10000 ∧ m'.read 27 = 0 ∧
      m'.rounds + left * (4 * n.toNat + 8) ≤ m.rounds + 0x10000 * (4 * n.toNat + 8) ∧
      follow t.view left x.toNat = T) (Q := fun m' => Read m m' n.toNat T) ?_ ?_ ?_
  · rintro left x m' ⟨le, z, rs, e⟩
    rw [follow_succ] at e
    rw [Nat.add_mul, Nat.one_mul] at rs
    dsimp only
    obtain ⟨k, r, c⟩ := named_did (m := m'.tick) t (number := x) hn
    rw [Mem.rounds_tick] at c
    generalize named t x m'.tick = m1 at k r c
    generalize Spec.Hii.named t.view x.toNat = A at e r
    simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have z1 : m1.read 27 = 0 := (k 27 (by decide)).trans z
    generalize left * (4 * n.toNat + 8) = later at rs
    cases A with
    | none =>
      dsimp only at r e
      rw [ite_eq_left r]
      subst e
      exact ⟨z1, by omega⟩
    | some a =>
      dsimp only at r e
      obtain ⟨r0, ⟨-, -, r3, r4, r5, -, -, r8⟩, r9, r10⟩ := r
      have e2 : m1.read 3 = 2 ↔ a.found.kind = 2 := by rw [eq_nat, r3]; exact Iff.rfl
      have e3 : m1.read 3 = 3 ↔ a.found.kind = 3 := by rw [eq_nat, r3]; exact Iff.rfl
      rw [ite_eq_right (show ¬ m1.read 0 = 0 by rw [r0]; decide)]
      by_cases d2 : a.found.kind = 2
      · rw [ite_eq_left (e2.mpr d2)]
        rw [ite_eq_left d2] at e
        subst e
        refine ⟨⟨read_same, ?_, ?_, ?_, ?_⟩, by rw [Mem.rounds_put]; omega⟩
        · rw [read_other (by decide)]; exact r8
        · rw [read_other (by decide)]; exact r4
        · rw [read_other (by decide)]; exact r9
        · rw [read_other (by decide)]; exact r10
      rw [ite_eq_right (mt e2.mp d2)]
      rw [ite_eq_right d2] at e
      by_cases d3 : a.found.kind = 3
      · rw [ite_eq_left (e3.mpr d3)]
        rw [ite_eq_left d3] at e
        exact ⟨by omega, z1, by omega, by rw [r5]; exact e⟩
      · rw [ite_eq_right (mt e3.mp d3)]
        rw [ite_eq_right d3] at e
        subst e
        exact ⟨z1, by omega⟩
  · rintro x m' ⟨-, z, rs, e⟩
    have e : none = T := e
    subst e
    exact ⟨z, by omega⟩
  · exact ⟨by omega, read_same, by rw [Mem.rounds_put, top]; exact Nat.le_refl _, hT⟩

/-! ## Fonts -/

/-- What looking for a font leaves. -/
structure Lettered (m m' : Mem w) (n : Nat) (F : Option (Nat × Nat × Nat × Nat)) : Prop where
  /-- The answer. -/
  right : match F with
    | none => m'.read 0 = 0
    | some f => m'.read 0 = 1 ∧ (m'.read 1).toNat = f.1 ∧ (m'.read 2).toNat = f.2.1 ∧
      (m'.read 3).toNat = f.2.2.1 ∧ (m'.read 4).toNat = f.2.2.2
  /-- It makes a few rounds for each byte. -/
  rounds : m'.rounds ≤ m.rounds + 3 * n + 5

theorem font_did (t : Input n) {place : UInt64} (hn : n.toNat < 2 ^ 32) (hp : place.toNat < 2 ^ 33) :
    Lettered m (font t place m) n.toNat (Spec.Hii.font t.view place.toNat) := by
  have lt := blocks_lt t
  unfold font Spec.Hii.font
  dsimp only
  have pz : place = 0 ↔ place.toNat = 0 := eq_nat
  have eq : (if place = 0 then t.word 8 else place).toNat =
      if place.toNat = 0 then Spec.Hii.blocks t.view 0 else place.toNat := by
    by_cases d : place.toNat = 0
    · rw [ite_eq_left (pz.mpr d), ite_eq_left d, blocks_eq]
    · rw [ite_eq_right (mt pz.mp d), ite_eq_right d]
  have lt : (if place = 0 then t.word 8 else place).toNat < 2 ^ 33 := by split <;> omega
  rw [← eq, show t.view.size = n.toNat from rfl]
  generalize (if place = 0 then t.word 8 else place) = from_ at lt
  obtain ⟨ck, cr, -, cf, cn⟩ := go_did (m := put m 0 0) t (stop := n) (number := 0) (fonts := 1)
    (place := from_) (by omega) lt
  rw [Mem.rounds_put] at cn
  generalize go t n 0 1 from_ (put m 0 0) = m1 at ck cr cf cn
  simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at cr cf ⊢
  generalize Spec.Hii.go t.view n.toNat 0 1 from_.toNat = W at cr cf
  have k0 : m1.read 0 = 0 := (ck 0 (by decide)).trans read_same
  have cond : m1.read 24 = 2 ↔ W.kind = 2 := by rw [eq_nat, cr]; exact Iff.rfl
  by_cases d1 : W.kind = 2
  case neg =>
    rw [ite_eq_right (mt cond.mp d1), ite_eq_right d1]
    exact ⟨k0, by omega⟩
  rw [ite_eq_left (cond.mpr d1), ite_eq_left d1]
  obtain ⟨hd, two, so⟩ := cf d1
  obtain ⟨r12, r13, r14, r15, r16, r17, r18, r19⟩ := hd.rest two
  obtain ⟨st, -, lm⟩ := so.start
  obtain ⟨ak, ar⟩ := after_did (m := m1) t (stop := m1.read 18) (wide := 2) (also := 0) (count := 1)
    (.inr rfl) (place := m1.read 17) (by omega) (by omega)
  rw [r17, r18] at ar
  generalize after t (m1.read 18) 2 0 1 (m1.read 17) m1 = m2 at ak ar
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at ar
  generalize hA : Spec.Hii.after t.view W.found.limit 2 0 1 W.found.start = A at ar
  cases A with
  | none =>
    dsimp only at ar ⊢
    rw [ite_eq_left ar.1]
    exact ⟨(ak 0 (by decide) (by decide)).trans k0, by omega⟩
  | some e =>
  obtain ⟨e1, e2, e3, e4⟩ := ar
  have s2 := (texts_some hA).2.2 (by decide)
  dsimp only
  rw [ite_eq_right (show ¬ m2.read 21 = 0 by
    rw [eq_nat, e1]; exact Nat.ne_of_gt (by rw [UInt64.toNat_zero]; omega))]
  refine ⟨?_, by simp only [Mem.rounds_put]; omega⟩
  simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
  rw [ak 12 (by decide) (by decide), ak 13 (by decide) (by decide), ak 15 (by decide) (by decide)]
  exact ⟨trivial, r12, r13, e1, r15⟩

end LeanBoot.Core.Hii

/-!
# Lists of packages: the calls

`caller` is every linked call but one beside its specification. `follower` is the one that finds a
string. It has a budget of its own, since a number can stand for the string of another one.
-/

namespace LeanBoot.Core.Hii

open LeanBoot.Core.DeviceTree (bytes input input_view)
open LeanBoot.Spec.Hii (Question ask answer)
open Mem (word put)

variable {n w : UInt64} {m : Mem w}

/-- What a caller asks, in the words that it hands over. -/
inductive Call where
  /-- Whether a list is good. -/
  | good
  /-- The package at a place. -/
  | package (place : UInt64)
  /-- The next package of a type. -/
  | typed (kind low high place : UInt64)
  /-- What a package of strings holds. -/
  | strings
  /-- The block of a number. -/
  | named (number : UInt64)
  /-- The next font. -/
  | font (place : UInt64)
  /-- The name in a package that is one font. -/
  | face
  /-- A keyboard layout. -/
  | layout (i place : UInt64)

/-- The question that it stands for. -/
def Call.question : Call → Question
  | .good => .good
  | .package place => .package place.toNat
  | .typed kind low high place => .typed kind.toNat low.toNat high.toNat place.toNat
  | .strings => .strings
  | .named number => .named number.toNat
  | .font place => .font place.toNat
  | .face => .face
  | .layout i place => .layout i.toNat place.toNat

/-- How many numbers an answer has. -/
def Call.count : Call → Nat
  | .good => 0
  | .package _ => 2
  | .typed .. => 1
  | .strings => 5
  | .named _ => 10
  | .font _ => 4
  | .face => 1
  | .layout .. => 1

/-- What the words say: word 0 whether there is an answer, and the words after it the answer. -/
noncomputable def said (m : Mem w) (count : Nat) : Option (List Nat) :=
  if m.read 0 = 0 then none else some ((List.range count).map fun i => (m.read (i + 1)).toNat)

theorem said_none {count : Nat} (h : m.read 0 = 0) : said m count = none := ite_eq_left h

theorem said_some {count : Nat} {l : List Nat} (h : m.read 0 = 1)
    (e : (List.range count).map (fun i => (m.read (i + 1)).toNat) = l) : said m count = some l := by
  unfold said
  rw [h, e]; rfl

theorem fits_iff {place : UInt64} : fits n place = true ↔ ¬ (2 ^ 32 ≤ n.toNat ∨ n.toNat < place.toNat) := by
  unfold fits
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
    UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- The most rounds of one of these calls. -/
def mostRounds (n : UInt64) : Nat := 5 * n.toNat + 16

/-- That a call answers `A`, and in how many rounds. -/
def Answers (m m' : Mem w) (n : UInt64) (count : Nat) (A : Option (List Nat)) : Prop :=
  said m' count = A ∧ m'.rounds ≤ m.rounds + mostRounds n

theorem ask_none {q : Question} {b : Bytes} (h : 2 ^ 32 ≤ b.size ∨ b.size < q.place) : ask q b = none :=
  ite_eq_left h

theorem ask_some {q : Question} {b : Bytes} (h : ¬ (2 ^ 32 ≤ b.size ∨ b.size < q.place)) :
    ask q b = answer b q := ite_eq_right h

/-- A call that refuses what is too large. -/
theorem guarded {t : Input n} {q : Question} {place : UInt64} {count : Nat} {m' : Mem w}
    (hq : q.place = place.toNat)
    (h : n.toNat < 2 ^ 32 → place.toNat ≤ n.toNat → Answers m m' n count (answer t.view q)) :
    Answers m (if fits n place then m' else put m 0 0) n count (ask q t.view) := by
  unfold ask
  rw [show t.view.size = n.toNat from rfl, hq]
  by_cases d : 2 ^ 32 ≤ n.toNat ∨ n.toNat < place.toNat
  · rw [ite_eq_right (mt fits_iff.mp (not_not_intro d)), ite_eq_left d]
    exact ⟨said_none read_same, by rw [Mem.rounds_put]; unfold mostRounds; omega⟩
  · rw [ite_eq_left (fits_iff.mpr d), ite_eq_right d]
    exact h (by omega) (by omega)

theorem good_call (t : Input n) : Answers m (goodCall n w t m) n 0 (ask .good t.view) := by
  unfold goodCall
  rw [after_eq]
  refine guarded rfl fun hn _ => ?_
  obtain ⟨h1, h2⟩ := good_did (m := m) t hn
  refine ⟨?_, by unfold mostRounds; omega⟩
  unfold answer
  dsimp only
  by_cases d : Spec.Hii.good t.view = true
  · rw [ite_eq_left d]; rw [ite_eq_left d] at h1; exact said_some h1 rfl
  · rw [ite_eq_right d]; rw [ite_eq_right d] at h1; exact said_none h1

theorem package_call (t : Input n) {place : UInt64} :
    Answers m (packageCall n w place t m) n 2 (ask (.package place.toNat) t.view) := by
  have refused : Answers m (put m 0 0) n 2 none :=
    ⟨said_none read_same, by unfold mostRounds; rw [Mem.rounds_put]; omega⟩
  unfold packageCall
  rw [after_eq]
  by_cases d : 2 ^ 32 ≤ n.toNat ∨ n.toNat < place.toNat
  · rw [Bool.eq_false_iff.mpr (mt fits_iff.mp (not_not_intro d)), ask_none d]
    exact refused
  rw [fits_iff.mpr d, ask_some d, Bool.true_and]
  unfold answer
  dsimp only
  rw [(package_eq t (place := place) (by omega)).1]
  by_cases c : package t place = true
  · rw [ite_eq_left c, ite_eq_left c]
    refine ⟨said_some ((read_other (by decide)).trans ((read_other (by decide)).trans read_same)) ?_,
      by unfold mostRounds; simp only [Mem.rounds_put]; omega⟩
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Mem.read_put, UInt64.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceEqDiff, reduceIte]
  · rw [ite_eq_right c, ite_eq_right c]
    exact refused

theorem typed_call (t : Input n) {kind low high place : UInt64} :
    Answers m (typedCall n w kind low high place t m) n 1
      (ask (.typed kind.toNat low.toNat high.toNat place.toNat) t.view) := by
  unfold typedCall
  rw [after_eq]
  refine guarded rfl fun hn hp => ?_
  obtain ⟨h1, h2⟩ := typed_did (m := m) t (kind := kind) (low := low) (high := high) hn hp
  refine ⟨?_, by unfold mostRounds; omega⟩
  unfold answer
  dsimp only
  generalize Spec.Hii.typed t.view kind.toNat low.toNat high.toNat place.toNat = P at h1
  cases P with
  | none => exact said_none h1
  | some p => exact said_some h1.1 (congrArg (fun x => [x]) h1.2)

theorem strings_call (t : Input n) : Answers m (stringsCall n w t m) n 5 (ask .strings t.view) := by
  unfold stringsCall
  rw [after_eq]
  refine guarded rfl fun hn _ => ?_
  obtain ⟨-, h1, h2⟩ := strings_did (m := m) t (p := 0) (stop := n) (by omega) (by decide)
  rw [show (0 : UInt64).toNat = 0 from rfl] at h1 h2
  unfold answer
  dsimp only
  rw [show t.view.size = n.toNat from rfl]
  generalize strings t 0 n m = m1 at h1 h2
  refine ⟨?_, by unfold mostRounds; simp only [Mem.rounds_put]; omega⟩
  generalize Spec.Hii.strings t.view 0 n.toNat = S at h1
  simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  cases S with
  | none =>
    refine said_none ?_
    simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
    exact h1
  | some s =>
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h1
    refine said_some ?_ ?_
    · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
      exact a0
    · simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Mem.read_put, UInt64.toNat_ofNat,
        Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, a1, a2, a3, a4, a5]

theorem named_call (t : Input n) {number : UInt64} :
    Answers m (namedCall n w number t m) n 10 (ask (.named number.toNat) t.view) := by
  unfold namedCall
  rw [after_eq]
  refine guarded rfl fun hn _ => ?_
  obtain ⟨-, h1, h2⟩ := named_did (m := m) t (number := number) hn
  refine ⟨?_, by unfold mostRounds; omega⟩
  unfold answer
  dsimp only
  generalize Spec.Hii.named t.view number.toNat = A at h1
  cases A with
  | none => exact said_none h1
  | some a =>
    obtain ⟨r0, ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩, r9, r10⟩ := h1
    refine said_some r0 ?_
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Nat.reduceAdd, r1, r2, r3, r4, r5,
      r6, r7, r8, r9, r10]

theorem font_call (t : Input n) {place : UInt64} :
    Answers m (fontCall n w place t m) n 4 (ask (.font place.toNat) t.view) := by
  unfold fontCall
  rw [after_eq]
  refine guarded rfl fun hn hp => ?_
  obtain ⟨h1, h2⟩ := font_did (m := m) t (place := place) hn (by omega)
  refine ⟨?_, by unfold mostRounds; omega⟩
  unfold answer
  dsimp only
  generalize Spec.Hii.font t.view place.toNat = F at h1
  cases F with
  | none => exact said_none h1
  | some f =>
    obtain ⟨r0, r1, r2, r3, r4⟩ := h1
    refine said_some r0 ?_
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Nat.reduceAdd, r1, r2, r3, r4]

theorem face_call (t : Input n) : Answers m (faceCall n w t m) n 1 (ask .face t.view) := by
  unfold faceCall
  rw [after_eq]
  refine guarded rfl fun hn _ => ?_
  obtain ⟨-, h1⟩ := after_did (m := m) t (stop := n) (wide := 2) (also := 0) (count := 1) (place := 26)
    (.inr rfl) (by omega) (by decide)
  unfold answer Spec.Hii.face
  dsimp only
  rw [show t.view.size = n.toNat from rfl]
  generalize after t n 2 0 1 26 m = m1 at h1
  simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h1 ⊢
  generalize hA : Spec.Hii.after t.view n.toNat 2 0 1 26 = A at h1
  have a0 : ∀ v, (put (put m1 0 v) 1 (m1.read 21)).read 0 = v := fun v =>
    (read_other (by decide)).trans read_same
  cases A with
  | none =>
    refine ⟨said_none ((a0 _).trans (ite_eq_left h1.1)), ?_⟩
    unfold mostRounds; simp only [Mem.rounds_put]; omega
  | some e =>
    obtain ⟨e1, e2, e3, e4⟩ := h1
    refine ⟨said_some ((a0 _).trans (ite_eq_right ?_))
      (congrArg (fun x => [x]) ((congrArg UInt64.toNat read_same).trans e1)), ?_⟩
    · rw [eq_nat, e1]; exact Nat.ne_of_gt (by rw [UInt64.toNat_zero]; omega)
    · have := (texts_some hA).2.2 (by decide)
      unfold mostRounds; simp only [Mem.rounds_put]; omega

theorem layout_call (t : Input n) {i place : UInt64} :
    Answers m (layoutCall n w i place t m) n 1 (ask (.layout i.toNat place.toNat) t.view) := by
  unfold layoutCall
  rw [after_eq]
  have refused : Answers m (put m 0 0) n 1 none :=
    ⟨said_none read_same, by unfold mostRounds; rw [Mem.rounds_put]; omega⟩
  by_cases d : 2 ^ 32 ≤ n.toNat ∨ n.toNat < place.toNat
  · rw [Bool.eq_false_iff.mpr (mt fits_iff.mp (not_not_intro d)), ask_none d]
    exact refused
  rw [fits_iff.mpr d, ask_some d, Bool.true_and]
  unfold answer Spec.Hii.nth
  dsimp only
  rw [← show (t.half 4).toNat = t.view.little 4 2 from half_eq t 4 (by decide),
    show t.view.size = n.toNat from rfl]
  by_cases c : i.toNat < (t.half 4).toNat
  · rw [decide_eq_true (UInt64.lt_iff_toNat_lt.mpr c), ite_eq_left c, Bool.true_and,
      (layout_eq t (stop := n) (place := place) (by omega)).1]
    by_cases g : layout t n place = true
    · rw [ite_eq_left g, ite_eq_left g]
      exact ⟨said_some ((read_other (by decide)).trans read_same)
        (congrArg (fun x => [x]) (congrArg UInt64.toNat read_same)),
        by unfold mostRounds; simp only [Mem.rounds_put]; omega⟩
    · rw [ite_eq_right g, ite_eq_right g]
      exact refused
  · rw [decide_eq_false (mt UInt64.lt_iff_toNat_lt.mp c), ite_eq_right c]
    exact refused

/-! ## The two cores -/

/-- One of the calls, run. -/
def Call.run (c : Call) (t : Input n) (m : Mem w) : Mem w :=
  match c with
  | .good => goodCall n w t m
  | .package place => packageCall n w place t m
  | .typed kind low high place => typedCall n w kind low high place t m
  | .strings => stringsCall n w t m
  | .named number => namedCall n w number t m
  | .font place => fontCall n w place t m
  | .face => faceCall n w t m
  | .layout i place => layoutCall n w i place t m

theorem run_did (c : Call) (t : Input n) : Answers m (c.run t m) n c.count (ask c.question t.view) := by
  cases c with
  | good => exact good_call t
  | package => exact package_call t
  | typed => exact typed_call t
  | strings => exact strings_call t
  | named => exact named_call t
  | font => exact font_call t
  | face => exact face_call t
  | layout => exact layout_call t

/-- The linked calls but the one that finds a string. Their input is the call, the bytes, and what the
words held before. -/
noncomputable def caller : LeanBoot.Core Sizes (Call × (Nat → UInt8) × (Nat → UInt64)) (Option (List Nat)) where
  specification s i := ask i.1.question (bytes s.bytes.toNat i.2.1)
  running s i := said (i.1.run (input s.bytes i.2.1) (s.mem i.2.2)) i.1.count
  rounds s i := spent (i.1.run (input s.bytes i.2.1) (s.mem i.2.2))
  budget s := mostRounds s.bytes

theorem caller_kept : caller.Promise where
  equal s i := by
    have := (run_did (m := s.mem i.2.2) i.1 (input s.bytes i.2.1)).1
    rw [input_view] at this
    exact this
  bounded s i := by
    have := (run_did (m := s.mem i.2.2) i.1 (input s.bytes i.2.1)).2
    rw [show (s.mem i.2.2).rounds = 0 from rfl, Nat.zero_add] at this
    exact this

/-- The most rounds to find a string. -/
def mostFollowed (n : UInt64) : Nat := 0x10000 * (4 * n.toNat + 8)

theorem string_call (t : Input n) {number : UInt64} :
    said (stringCall n w number t m) 4 = ask (.string number.toNat) t.view ∧
      (stringCall n w number t m).rounds ≤ m.rounds + mostFollowed n := by
  unfold stringCall
  rw [after_eq]
  by_cases d : 2 ^ 32 ≤ n.toNat ∨ n.toNat < 0
  · rw [ite_eq_right (mt (fits_iff (place := 0)).mp (not_not_intro d)), ask_none d]
    exact ⟨said_none read_same, Nat.le_add_right _ _⟩
  rw [ite_eq_left ((fits_iff (place := 0)).mpr d), ask_some d]
  unfold answer
  obtain ⟨h1, h2⟩ := string_did (m := m) t (number := number) (by omega)
  dsimp only
  generalize string t number m = m1 at h1 h2
  refine ⟨?_, h2⟩
  generalize Spec.Hii.string t.view number.toNat = T at h1
  simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  cases T with
  | none =>
    refine said_none ?_
    simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
    exact h1
  | some s =>
    obtain ⟨a0, a1, a2, a3, a4⟩ := h1
    refine said_some ?_ ?_
    · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
      exact a0
    · simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Mem.read_put, UInt64.toNat_ofNat,
        Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, a1, a2, a3, a4]

/-- The linked call `lean_boot_hii_string`. Its input is the number, the bytes, and what the words held
before. -/
noncomputable def follower : LeanBoot.Core Sizes (UInt64 × (Nat → UInt8) × (Nat → UInt64)) (Option (List Nat)) where
  specification s i := ask (.string i.1.toNat) (bytes s.bytes.toNat i.2.1)
  running s i := said (stringCall s.bytes s.words i.1 (input s.bytes i.2.1) (s.mem i.2.2)) 4
  rounds s i := spent (stringCall s.bytes s.words i.1 (input s.bytes i.2.1) (s.mem i.2.2))
  budget s := mostFollowed s.bytes

theorem follower_kept : follower.Promise where
  equal s i := by
    have := (string_call (m := s.mem i.2.2) (input s.bytes i.2.1) (number := i.1)).1
    rw [input_view] at this
    exact this
  bounded s i := by
    have := (string_call (m := s.mem i.2.2) (input s.bytes i.2.1) (number := i.1)).2
    rw [show (s.mem i.2.2).rounds = 0 from rfl, Nat.zero_add] at this
    exact this

end LeanBoot.Core.Hii
