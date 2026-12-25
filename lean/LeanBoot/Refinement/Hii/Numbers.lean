-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Hii.Strings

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
