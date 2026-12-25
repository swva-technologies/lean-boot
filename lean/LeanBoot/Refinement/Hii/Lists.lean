-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Hii.Strings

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
