-- SPDX-License-Identifier: MIT
import LeanBoot.Authenticode.Impl
import LeanBoot.Authenticode.Spec
import LeanBoot.DeviceTree.Refinement.Linked

/-!
# What is hashed of a program: the linked call

`divider` is the linked call beside its specification.
-/

namespace LeanBoot.Core.Authenticode

open LeanBoot.Core.DeviceTree (bytes input input_view)
open LeanBoot.Spec.Authenticode (Places)

variable {n w : UInt64}

/-- The answer that the words hold. -/
noncomputable def told (m : Mem w) : Option Places :=
  if m.read 0 = 0 then some ⟨(m.read 1).toNat, (m.read 2).toNat, (m.read 3).toNat, (m.read 4).toNat⟩ else none

theorem told_answer (m : Mem w) (a b c d : UInt64) :
    told (answer m a b c d) = some ⟨a.toNat, b.toNat, c.toNat, d.toNat⟩ := by
  simp [told, answer]

theorem told_refused (m : Mem w) : told (m.put 0 1) = none := by simp [told]

theorem places_did (t : Input n) (m : Mem w) :
    told (places t m) = Spec.Authenticode.places t.view ∧ (places t m).rounds = m.rounds := by
  have hn := n.toNat_lt
  have e0 := word_eq t 0x3c (by decide)
  have l0 := little_lt t.view 4 0x3c
  have c60 : (0x3c : UInt64).toNat = 0x3c := rfl
  rw [c60] at e0
  unfold places Spec.Authenticode.places
  simp only
  rw [← e0] at l0 ⊢
  generalize t.word 0x3c = h at l0
  rw [show (256 : Nat) ^ 4 = 4294967296 from rfl] at l0
  have add : ∀ c : UInt64, c.toNat < 256 → (h + c).toNat = h.toNat + c.toNat := fun c hc => by
    rw [UInt64.toNat_add]; omega
  have a24 := add 24 (by decide); have a88 := add 88 (by decide); have a132 := add 132 (by decide)
  have a136 := add 136 (by decide); have a168 := add 168 (by decide)
  have a172 := add 172 (by decide); have a176 := add 176 (by decide)
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at a24 a88 a132 a136 a168 a172 a176
  have half := half_eq t (h + 24) (by omega)
  have many := word_eq t (h + 132) (by omega)
  have start := word_eq t (h + 168) (by omega)
  have length := word_eq t (h + 172) (by omega)
  rw [a24] at half; rw [a132] at many; rw [a168] at start; rw [a172] at length
  have s4 := little_lt t.view 4 (h.toNat + 168)
  have l4 := little_lt t.view 4 (h.toNat + 172)
  rw [← start] at s4; rw [← length] at l4
  rw [show (256 : Nat) ^ 4 = 4294967296 from rfl] at s4 l4
  rw [← half, ← many, ← start, ← length]
  generalize t.word (h + 168) = s at s4; generalize t.word (h + 172) = l at l4
  generalize t.word (h + 132) = k; generalize t.half (h + 24) = kind
  have size : t.view.size = n.toNat := rfl
  rw [size]
  have p1 : n < h + 136 ∨ kind ≠ 0x20b ↔ n.toNat < h.toNat + 136 ∨ kind.toNat ≠ 0x20b := by
    rw [UInt64.lt_iff_toNat_lt, a136, Ne, ← UInt64.toNat_inj]; rfl
  have p2 : k ≤ 4 ↔ k.toNat ≤ 4 := UInt64.le_iff_toNat_le
  have p3 : n < h + 176 ↔ n.toNat < h.toNat + 176 := by rw [UInt64.lt_iff_toNat_lt, a176]
  have p4 : l = 0 ↔ l.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  have p5 : h + 176 ≤ s ∧ s + l = n ↔ h.toNat + 176 ≤ s.toNat ∧ s.toNat + l.toNat = n.toNat := by
    rw [UInt64.le_iff_toNat_le, a176, ← UInt64.toNat_inj, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  simp only [p1, p2, p3, p4, p5]
  by_cases c1 : n.toNat < h.toNat + 136 ∨ kind.toNat ≠ 0x20b
  · simp only [c1, ite_true]; exact ⟨told_refused m, rfl⟩
  simp only [c1, ite_false]
  by_cases c2 : k.toNat ≤ 4
  · simp only [c2, ite_true, told_answer, a88]; exact ⟨trivial, rfl⟩
  simp only [c2, ite_false]
  by_cases c3 : n.toNat < h.toNat + 176
  · simp only [c3, ite_true]; exact ⟨told_refused m, rfl⟩
  simp only [c3, ite_false]
  by_cases c4 : l.toNat = 0
  · simp only [c4, ite_true, told_answer, a88, a168, a176]; exact ⟨trivial, rfl⟩
  simp only [c4, ite_false]
  by_cases c5 : h.toNat + 176 ≤ s.toNat ∧ s.toNat + l.toNat = n.toNat
  · simp only [c5, and_self, ite_true, told_answer, a88, a168, a176]; exact ⟨trivial, rfl⟩
  · simp only [c5, ite_false]; exact ⟨told_refused m, rfl⟩

/-- The linked call `lean_boot_authenticode_places` beside its specification. Its input is the file and
what the words held. It has no loop. -/
noncomputable def divider : LeanBoot.Core Sizes ((Nat → UInt8) × (Nat → UInt64)) (Option Places) where
  specification s i := Spec.Authenticode.places (bytes s.bytes.toNat i.1)
  running s i := told (placesCall s.bytes s.words (input s.bytes i.1) (s.mem i.2))
  rounds s i := (placesCall s.bytes s.words (input s.bytes i.1) (s.mem i.2)).rounds
  budget _ := 0

theorem divider_kept : divider.Promise where
  equal s i := by
    have := (places_did (input s.bytes i.1) (s.mem i.2)).1
    rw [input_view] at this
    simp only [divider, placesCall]
    exact this
  bounded s i := by
    have := (places_did (input s.bytes i.1) (s.mem i.2)).2
    simp only [divider, placesCall]
    exact Nat.le_of_eq (this.trans (s.mem_rounds _))

end LeanBoot.Core.Authenticode
