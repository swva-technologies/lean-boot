-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Variables.Search

/-!
# Variables: what taking one away does
-/

namespace LeanBoot.Core.Variables

open LeanBoot.Spec.Variables
open Mem (word put)

variable {n d w : UInt64} {m m' : Mem w} {p : UInt64} {e : Entry}

theorem shut_did {pre post : List Entry} (r : Real w) (h : In m (pre ++ e :: post))
    (hp : p.toNat = total pre) : In (shut p m) (pre ++ post) ∧
      (∀ j < 32, j ≠ 2 → (shut p m).read j = m.read j) ∧
      (shut p m).rounds ≤ m.rounds + total post := by
  have lt := room_lt w
  have v := h.var hp
  have sz := v.size r
  have fits := h.fits
  have used := h.used
  rw [total_append, total_cons] at fits used
  have two : (2 : UInt64).toNat = 2 := rfl
  unfold shut
  dsimp only
  generalize sizeAt m p = size at sz
  have left_ : (word m 2 - size).toNat = total pre + total post := by
    rw [less (by rw [Mem.word_eq, two, used, sz]; omega), Mem.word_eq, two, used, sz]; omega
  generalize word m 2 - size = left at left_
  have most : (left - p).toNat = total post := by rw [less (by omega)]; omega
  suffices q : ∀ m', m' = (loop (left - p) p m fun x m =>
      .again (x + 1) (store m x (load m (x + size)))) →
      (∀ j < 32 + total pre, m'.read j = m.read j) ∧ m'.rounds ≤ m.rounds + total post ∧
      ∀ j < total post, m'.read (32 + total pre + j) = m.read (32 + (total pre + e.size) + j) by
    obtain ⟨q1, q2, q3⟩ := q _ rfl
    generalize (loop (left - p) p m fun x m =>
      .again (x + 1) (store m x (load m (x + size)))) = m' at q1 q2 q3
    have b := h.holds
    rw [encodeAll_append, encodeAll_cons, holds_append, holds_append, encodeAll_length,
      encode_length, Nat.zero_add] at b
    refine ⟨⟨by simp [left_], ?_, by simp; omega⟩, fun j hj h2 => ?_, by simpa using q2⟩
    · rw [encodeAll_append, holds_append, encodeAll_length, Nat.zero_add]
      refine ⟨b.1.same fun j _ hj => ?_, fun j hj => ?_⟩
      · rw [Mem.read_put]
        exact (ite_eq_right (by rw [two]; omega)).trans (q1 _ (by simp at hj; omega))
      · rw [Mem.read_put]
        refine (ite_eq_right (by rw [two]; omega)).trans ?_
        rw [q3 j (by simpa using hj)]; exact b.2.2 j hj
    · rw [Mem.read_put]
      exact (ite_eq_right h2).trans (q1 j (by omega))
  rintro _ rfl
  refine loop_rule (P := fun left x m' => x.toNat + left = total pre + total post ∧
      total pre ≤ x.toNat ∧ (∀ j < 32 + total pre, m'.read j = m.read j) ∧
      m'.rounds + left ≤ m.rounds + total post ∧
      ∀ j, m'.read (32 + total pre + j) =
        if total pre + j < x.toNat then m.read (32 + (total pre + e.size) + j)
        else m.read (32 + total pre + j))
    (Q := fun m' => (∀ j < 32 + total pre, m'.read j = m.read j) ∧ m'.rounds ≤ m.rounds + total post ∧
      ∀ j < total post, m'.read (32 + total pre + j) = m.read (32 + (total pre + e.size) + j)) ?_ ?_ ?_
  · rintro left x m' ⟨hx, le, k, rs, q⟩
    have x1 : (x + 1).toNat = x.toNat + 1 := plus (by rw [UInt64.toNat_one]; omega)
    have xr : x.toNat < room w := by omega
    refine ⟨by omega, by omega, fun j hj => ?_, by rw [store_rounds, Mem.rounds_tick]; omega,
      fun j => ?_⟩
    · rw [store_read xr, ite_eq_right (by omega)]; exact k j hj
    · rw [store_read xr]
      by_cases c : total pre + j = x.toNat
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), load_at (by omega), Mem.read_tick, sz]
        have := q (j + e.size)
        rw [ite_eq_right (by omega)] at this
        rw [show 32 + (x.toNat + e.size) = 32 + total pre + (j + e.size) by omega, this]
        congr 1; omega
      · rw [ite_eq_right (by omega), Mem.read_tick, q j]
        by_cases c' : total pre + j < x.toNat
        · rw [ite_eq_left c', ite_eq_left (by omega)]
        · rw [ite_eq_right c', ite_eq_right (by omega)]
  · rintro x m' ⟨hx, le, k, rs, q⟩
    exact ⟨k, by omega, fun j hj => by rw [q j, ite_eq_left (by omega)]⟩
  · rw [most]
    exact ⟨by omega, by omega, fun _ _ => rfl, by omega, fun j => by rw [ite_eq_right (by omega)]⟩

end LeanBoot.Core.Variables
