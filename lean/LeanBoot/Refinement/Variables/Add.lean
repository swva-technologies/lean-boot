-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Variables.Search

/-!
# Variables: what writing one does
-/

namespace LeanBoot.Core.Variables

open LeanBoot.Spec.Variables
open Mem (word put)

variable {n d w : UInt64} {m m' : Mem w} {p : UInt64} {e : Entry}

/-- What writing `c` words at `q` leaves. -/
structure Wrote (m m' : Mem w) (q c : Nat) (value : Nat → UInt64) : Prop where
  /-- They are there. -/
  new : ∀ j < c, m'.read (32 + q + j) = value j
  /-- Everything else is as it was. -/
  keeps : ∀ j, j < 32 + q ∨ 32 + q + c ≤ j → m'.read j = m.read j
  /-- One round for each. -/
  rounds : m'.rounds = m.rounds + c

theorem fill {to most : UInt64} {make : UInt64 → Mem w → UInt64} {value : Nat → UInt64} {q c : Nat}
    (hq : to.toNat = q) (hc : most.toNat = c) (fits : q + c ≤ room w)
    (did : ∀ (j : UInt64) (m' : Mem w), j.toNat < c → (∀ i < 32 + q, m'.read i = m.read i) →
      make j m' = value j.toNat) :
    Wrote m (loop most 0 m fun j m => .again (j + 1) (store m (to + j) (make j m))) q c value := by
  have lt := room_lt w
  refine loop_rule (P := fun left x m' => x.toNat + left = c ∧
      (∀ j < x.toNat, m'.read (32 + q + j) = value j) ∧
      (∀ j, j < 32 + q ∨ 32 + q + x.toNat ≤ j → m'.read j = m.read j) ∧
      m'.rounds = m.rounds + x.toNat) (Q := fun m' => Wrote m m' q c value) ?_ ?_ ?_
  · rintro left x m' ⟨hx, new, k, rs⟩
    have x1 : (x + 1).toNat = x.toNat + 1 := plus (by rw [UInt64.toNat_one]; omega)
    have tx : (to + x).toNat = q + x.toNat := by rw [plus (by omega), hq]
    have xr : (to + x).toNat < room w := by omega
    refine ⟨by omega, fun j hj => ?_, fun j hj => ?_, by rw [store_rounds, Mem.rounds_tick, rs, x1]; omega⟩
    · rw [store_read xr, tx]
      by_cases e : j = x.toNat
      · rw [ite_eq_left (by omega), e]
        exact did x m'.tick (by omega) fun i hi => k i (.inl hi)
      · rw [ite_eq_right (by omega)]; exact new j (by omega)
    · rw [store_read xr, tx, ite_eq_right (by omega)]; exact k j (by omega)
  · rintro x m' ⟨hx, new, k, rs⟩
    have : x.toNat = c := by omega
    exact ⟨this ▸ new, this ▸ k, this ▸ rs⟩
  · exact ⟨by simp [hc], by simp, fun _ _ => rfl, by simp⟩

theorem putName_did (t : Input n) {to : UInt64} (hn : n.toNat + 7 < 2 ^ 64)
    (fits : to.toNat + wordsFor n.toNat ≤ room w) :
    Wrote m (putName t to m) to.toNat (wordsFor n.toNat) (packed (bytesOf t)) :=
  fill (make := fun j _ => eight t (8 * j)) rfl (wordsOf_eq hn) fits fun j _ hj _ =>
    eight_eq t (by unfold wordsFor at hj; omega)

/-- Bytes that are in the words from `q` on. -/
def Bytes (m : Mem w) (q : Nat) (l : List UInt8) : Prop :=
  ∀ j < wordsFor l.length, m.read (32 + (q + j)) = packed l j

theorem byteAt_append (a b : List UInt8) (i : Nat) :
    byteAt (a ++ b) i = if i < a.length then byteAt a i else byteAt b (i - a.length) := by
  unfold byteAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

theorem joined_eq {u : Input d} {from_ old : UInt64} {l : List UInt8} (hl : old.toNat = l.length)
    (has : Bytes m from_.toNat l) (fits : l = [] ∨ from_.toNat + wordsFor l.length ≤ room w)
    (i : UInt64) : (joined u m from_ old i).toNat = byteAt (l ++ bytesOf u) i.toNat := by
  have lt := room_lt w
  have i8 : (i / 8).toNat = i.toNat / 8 := by
    simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  unfold joined
  rw [byteAt_append, ← hl]
  by_cases c : i < old
  · have c' := UInt64.lt_iff_toNat_lt.mp c
    rw [ite_eq_left c, ite_eq_left c', ← byteOf_packed]
    have ne : l ≠ [] := by rintro rfl; simp at hl; omega
    have f := fits.resolve_left ne
    have q : i.toNat / 8 < wordsFor l.length := by unfold wordsFor; omega
    rw [load_at (by omega), i8, has _ q]
    unfold byteOf
    generalize packed l (i.toNat / 8) = x
    have s : (i % 8 * 8).toNat = i.toNat % 8 * 8 := by
      simp only [UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    simp only [UInt64.toNat_mod, UInt64.toNat_shiftRight, s, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (a := i.toNat % 8 * 8) (by omega)]
  · have c' : ¬ i.toNat < old.toNat := fun h => c (UInt64.lt_iff_toNat_lt.mpr h)
    rw [ite_eq_right c, ite_eq_right c', at_byte, less (by omega)]

theorem putData_did (u : Input d) {from_ old whole to : UInt64} {l : List UInt8}
    (hl : old.toNat = l.length) (hw : whole.toNat = l.length + d.toNat) (lw : whole.toNat + 7 < 2 ^ 64)
    (has : Bytes m from_.toNat l) (before : l = [] ∨ from_.toNat + wordsFor l.length ≤ to.toNat)
    (fits : to.toNat + wordsFor whole.toNat ≤ room w) :
    Wrote m (putData u from_ old whole to m) to.toNat (wordsFor whole.toNat)
      (packed (l ++ bytesOf u)) := by
  refine fill (make := fun j m => gather (fun i => joined u m from_ old i) (8 * j)) rfl
    (wordsOf_eq lw) fits fun j m' hj k => ?_
  have e : (8 * j).toNat = 8 * j.toNat := by
    unfold wordsFor at hj
    simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  refine gather_eq (by unfold wordsFor at hj; omega) (fun x h1 h2 => ?_) fun k => byteAt_lt _ _
  rw [joined_eq hl (fun j hj => ?_) (before.imp_right fun _ => by omega)]
  · congr 1; omega
  · have : l ≠ [] := by rintro rfl; simp [wordsFor] at hj
    rw [k _ (by have := before.resolve_left this; omega)]; exact has j hj

/-- Writing after the last variable. `l'` is the data that is there and goes in front of the new. -/
theorem add_did {l : List Entry} {l' : List UInt8} (h : In m l) (t : Input n) (u : Input d)
    {a b attributes from_ old : UInt64} (hl : old.toNat = l'.length)
    (has : Bytes m from_.toNat l') (before : l' = [] ∨ from_.toNat + wordsFor l'.length ≤ total l)
    (hn : n.toNat < 2 ^ 63) (hd : d.toNat < 2 ^ 63) (ho : l'.length < 2 ^ 60)
    (fits : total l + (⟨(a, b), bytesOf t, attributes, l' ++ bytesOf u⟩ : Entry).size ≤ room w) :
    In (add t u a b attributes from_ old m) (l ++ [⟨(a, b), bytesOf t, attributes, l' ++ bytesOf u⟩]) ∧
      (∀ j < 32, j ≠ 2 → (add t u a b attributes from_ old m).read j = m.read j) ∧
      (add t u a b attributes from_ old m).rounds =
        m.rounds + wordsFor n.toNat + wordsFor (l'.length + d.toNat) := by
  have lt := room_lt w
  have two : (2 : UInt64).toNat = 2 := rfl
  have three : (3 : UInt64).toNat = 3 := rfl
  have four : (4 : UInt64).toNat = 4 := rfl
  have fits' := fits
  simp only [Entry.size, bytesOf_length, List.length_append] at fits'
  have hp : (word m 2).toNat = total l := by rw [Mem.word_eq, two, h.used]
  have whole : (old + d).toNat = l'.length + d.toNat := by rw [plus (by omega), hl]
  have wn : (wordsOf n).toNat = wordsFor n.toNat := wordsOf_eq (by omega)
  have ww : (wordsOf (old + d)).toNat = wordsFor (l'.length + d.toNat) := by
    rw [wordsOf_eq (by omega), whole]
  unfold add
  dsimp only
  generalize word m 2 = p at hp
  have p1 : (p + 1).toNat = p.toNat + 1 := plus (by rw [UInt64.toNat_one]; omega)
  have p2 : (p + 2).toNat = p.toNat + 2 := plus (by rw [two]; omega)
  have p3 : (p + 3).toNat = p.toNat + 3 := plus (by rw [three]; omega)
  have p4 : (p + 4).toNat = p.toNat + 4 := plus (by rw [four]; omega)
  have p5 : (p + 5).toNat = p.toNat + 5 := plus (by rw [five_eq]; omega)
  have pn : (p + 5 + wordsOf n).toNat = p.toNat + 5 + wordsFor n.toNat := by
    rw [plus (by omega), p5, wn]
  have pe : (p + 5 + wordsOf n + wordsOf (old + d)).toNat =
      p.toNat + 5 + wordsFor n.toNat + wordsFor (l'.length + d.toNat) := by
    rw [plus (by omega), pn, ww]
  have s1 : ∀ j, (store (store (store (store (store m p a) (p + 1) b) (p + 2) n) (p + 3) (old + d))
      (p + 4) attributes).read j = if j = 32 + p.toNat + 4 then attributes
        else if j = 32 + p.toNat + 3 then old + d else if j = 32 + p.toNat + 2 then n
        else if j = 32 + p.toNat + 1 then b else if j = 32 + p.toNat then a else m.read j := fun j => by
    rw [store_read (by omega), store_read (by omega), store_read (by omega), store_read (by omega),
      store_read (by omega), p1, p2, p3, p4]
    simp only [Nat.add_assoc]
  have r1 : (store (store (store (store (store m p a) (p + 1) b) (p + 2) n) (p + 3) (old + d))
      (p + 4) attributes).rounds = m.rounds := by simp
  generalize store (store (store (store (store m p a) (p + 1) b) (p + 2) n) (p + 3) (old + d))
      (p + 4) attributes = m1 at s1 r1
  have n1 := putName_did (m := m1) t (to := p + 5) (by omega) (by omega)
  generalize putName t (p + 5) m1 = m2 at n1
  have low2 : ∀ j < 32 + p.toNat, m2.read j = m.read j := fun j hj => by
    rw [n1.keeps j (.inl (by omega)), s1]
    repeat rw [ite_eq_right (by omega)]
  have d1 := putData_did (m := m2) u (from_ := from_) (to := p + 5 + wordsOf n) hl whole (by omega)
    (fun j hj => by
      have : l' ≠ [] := by rintro rfl; simp [wordsFor] at hj
      rw [low2 _ (by have := before.resolve_left this; omega)]; exact has j hj)
    (before.imp_right fun _ => by omega) (by rw [whole]; omega)
  generalize putData u from_ old (old + d) (p + 5 + wordsOf n) m2 = m3 at d1
  have low3 : ∀ j < 32 + p.toNat, m3.read j = m.read j := fun j hj => by
    rw [d1.keeps j (.inl (by omega)), low2 j hj]
  have mid : ∀ j < 5, m3.read (32 + (p.toNat + j)) = m1.read (32 + (p.toNat + j)) := fun j hj => by
    rw [d1.keeps _ (.inl (by omega)), n1.keeps _ (.inl (by omega))]
  refine ⟨⟨?_, ?_, by simpa using fits⟩, fun j hj h2 => ?_, ?_⟩
  · simp only [Mem.read_put, two, ite_true, pe, total_append, total_cons, total_nil, Entry.size,
      bytesOf_length, List.length_append]
    omega
  · rw [encodeAll_append, holds_append, encodeAll_length, Nat.zero_add]
    constructor
    · refine h.holds.same fun j _ hj => ?_
      rw [Mem.read_put]
      exact (ite_eq_right (by rw [two]; omega)).trans (low3 _ (by simp at hj; omega))
    · rw [encodeAll_cons, show encodeAll [] = [] from rfl, List.append_nil, holds_encode, ← hp]
      have up : ∀ j v, m3.read (32 + j) = v → (put m3 2 (p + 5 + wordsOf n + wordsOf (old + d))).read
          (32 + j) = v := fun j v h => by
        rw [Mem.read_put]; exact (ite_eq_right (by rw [two]; omega)).trans h
      refine ⟨up _ _ ?_, up _ _ ?_, up _ _ ?_, up _ _ ?_, up _ _ ?_, fun j hj => up _ _ ?_,
        fun j hj => up _ _ ?_⟩
      · refine (mid 0 (by omega)).trans ?_
        rw [s1]; repeat rw [ite_eq_right (by omega)]
        exact ite_eq_left (by omega)
      · refine (mid 1 (by omega)).trans ?_
        rw [s1]; repeat rw [ite_eq_right (by omega)]
        exact ite_eq_left (by omega)
      · refine (mid 2 (by omega)).trans ?_
        rw [s1]; repeat rw [ite_eq_right (by omega)]
        rw [ite_eq_left (by omega)]; simp
      · refine (mid 3 (by omega)).trans ?_
        rw [s1, ite_eq_right (by omega), ite_eq_left (by omega), ← UInt64.toNat_inj, whole,
          ofNat_nat (by simp; omega)]; simp
      · refine (mid 4 (by omega)).trans ?_
        rw [s1, ite_eq_left (by omega)]
      · simp only [bytesOf_length] at hj
        rw [d1.keeps _ (.inl (by omega)), ← n1.new j hj, p5]
        congr 1; omega
      · simp only [bytesOf_length, List.length_append] at hj ⊢
        rw [← d1.new j (by rw [whole]; exact hj), pn]
        congr 1; omega
  · rw [Mem.read_put]; exact (ite_eq_right h2).trans (low3 j (by omega))
  · rw [Mem.rounds_put, d1.rounds, n1.rounds, r1, whole]

end LeanBoot.Core.Variables
