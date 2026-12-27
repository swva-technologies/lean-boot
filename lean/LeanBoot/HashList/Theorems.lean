-- SPDX-License-Identifier: MIT
import LeanBoot.Authenticode.Theorems
import LeanBoot.HashList.Refinement

/-!
# The checks before a program is loaded keep their promise

`allowed` is what the firmware does with the linked call that looks in a list. With `Authenticode.prepare`, it
keeps the promise about Secure Boot.
-/

namespace LeanBoot.Core.HashList

open LeanBoot.Core.DeviceTree (bytes)
open LeanBoot.Core.Authenticode (prepare prepare_places bytes_little kept_same hashed_iff message_places source
  source_mem source_order)
open LeanBoot.Spec.HashList (entry)

/-- The words that hold a hash, as SHA-256 leaves it in them. -/
def packed (hash : List UInt8) (j : Nat) : UInt64 :=
  .ofNat ((⟨32, fun i => hash.getD i 0⟩ : Bytes).little (8 * j) 8)

theorem held_packed {hash : List UInt8} (h : hash.length = 32) : held (packed hash) = hash := by
  have e : (⟨32, fun i => hash.getD i 0⟩ : Bytes).slice 0 32 = held (packed hash) := by
    rw [slice_held]
    intro j _
    have := little_lt ⟨32, fun i => hash.getD i 0⟩ 8 (8 * j)
    rw [packed, UInt64.toNat_ofNat', Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  rw [← e]
  refine List.ext_getElem (by simp [Bytes.slice, h]) fun i h1 h2 => ?_
  simp [Bytes.slice, List.getD_eq_getElem?_getD, h2]

/-- What the firmware does with the linked call: it has the hash in the first four words. No caller can hold 2^64
bytes, and SHA-256 gives 32. `others` is what the other words hold, which does not matter. -/
noncomputable def look (words : UInt64) (enough : 32 ≤ words.toNat) (others : Nat → UInt64) (list : Bytes)
    (hash : List UInt8) : Bool :=
  if list.size < 2 ^ 64 ∧ hash.length = 32 then
    asker.running ⟨.ofNat list.size, words, enough⟩
      (list.byte, fun j => if j < 4 then packed hash j else others j)
  else false

theorem good_iff (list : Bytes) : Spec.HashList.good list = true ↔
    list.little 0 8 = 0x4092504cc1c41626 ∧ list.little 8 8 = 0x28439336f941a9ac ∧
      list.little 16 4 = list.size ∧ list.little 20 4 = 0 ∧ list.little 24 4 = 48 ∧ list.size % 48 = 28 := by
  unfold Spec.HashList.good
  exact decide_eq_true_iff

/-- The bytes past the end of a list do not matter. -/
theorem allows_bytes (list : Bytes) (hash : List UInt8) :
    Spec.HashList.allows (bytes list.size list.byte) hash = true ↔ Spec.HashList.allows list hash = true := by
  have size : (bytes list.size list.byte).size = list.size := rfl
  have same : Spec.HashList.good (bytes list.size list.byte) = true ↔ Spec.HashList.good list = true := by
    rw [good_iff, good_iff, size]
    by_cases c : list.size % 48 = 28
    · rw [bytes_little (by omega), bytes_little (by omega), bytes_little (by omega), bytes_little (by omega),
        bytes_little (by omega)]
    · exact ⟨fun h => absurd h.2.2.2.2.2 c, fun h => absurd h.2.2.2.2.2 c⟩
  by_cases g : Spec.HashList.good list = true
  · have := good_size g
    rw [allows_iff g, allows_iff (same.mpr g), size]
    refine exists_congr fun i => and_congr_right fun hi => ?_
    have e : entry (bytes list.size list.byte) i = entry list i := by
      unfold entry Bytes.slice
      refine List.map_congr_left fun j hj => ?_
      have := List.mem_range.mp hj
      exact ite_eq_left (show 28 + 48 * i + 16 + j < list.size by omega)
    rw [e]
  · exact ⟨fun h => absurd h (allows_none (mt same.mp g) _), fun h => absurd h (allows_none g _)⟩

theorem look_iff (words : UInt64) (enough : 32 ≤ words.toNat) (others : Nat → UInt64) (list : Bytes)
    (hash : List UInt8) : look words enough others list hash = true ↔ Spec.HashList.allows list hash = true := by
  unfold look
  by_cases c : list.size < 2 ^ 64 ∧ hash.length = 32
  · have h : held (fun j => if j < 4 then packed hash j else others j) = hash := by
      rw [held_congr (b := packed hash) fun i hi => ite_eq_left hi, held_packed c.2]
    have s : asker.specification ⟨.ofNat list.size, words, enough⟩
        (list.byte, fun j => if j < 4 then packed hash j else others j) =
          Spec.HashList.allows (bytes list.size list.byte) hash := by
      simp only [asker, answers]
      rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt c.1]
    rw [ite_eq_left c, asker_kept.equal, s, allows_bytes]
  · rw [ite_eq_right c]
    refine ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd ?_ c⟩
    by_cases g : Spec.HashList.good list = true
    · have lt := little_lt list 4 16
      have e := ((good_iff list).mp g).2.2.1
      obtain ⟨i, _, e'⟩ := (allows_iff g hash).mp h
      exact ⟨by omega, by rw [← e']; exact Sha256.slice_length ..⟩
    · exact absurd h (allows_none g _)

/-- The checks before a program is loaded, as the linked calls make them. -/
theorem checks_kept (words : UInt64) (enough : 32 ≤ words.toNat) (others : Nat → UInt64) :
    SecureBoot.Promise (prepare words enough others) (look words enough others) where
  same_program f g a b ha hb h := by
    obtain ⟨p, hp, rfl⟩ := prepare_places ha
    obtain ⟨q, hq, rfl⟩ := prepare_places hb
    exact kept_same hp hq h
  kept_right file a ha := by
    obtain ⟨p, hp, rfl⟩ := prepare_places ha
    refine ⟨hp.shape.2.2.2.2, fun i hi => ⟨fun u => ?_, fun u => ?_⟩⟩
    · exact ite_eq_right fun c => (hashed_iff hp hi).mp c u
    · exact ite_eq_left ((hashed_iff hp hi).mpr u)
  cut_right file a ha h := by
    obtain ⟨p, hp, rfl⟩ := prepare_places ha
    have h : p.stop < file.size := h
    rcases hp.end_ with e | e
    · omega
    · exact e.2
  message_right file a ha := by
    obtain ⟨p, hp, rfl⟩ := prepare_places ha
    exact ⟨_, message_places hp, source_order hp _, source_mem hp⟩
  allows_right list hash := by
    rw [look_iff]
    by_cases g : Spec.HashList.good list = true
    · have x := (good_iff list).mp g
      rw [allows_iff g]
      constructor
      · intro ⟨i, hi, e⟩
        exact ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, list.size / 48, by omega, i, hi, e.symm⟩
      · intro ⟨_, _, _, _, _, count, hc, i, hi, e⟩
        exact ⟨i, by omega, e.symm⟩
    · refine ⟨fun h => absurd h (allows_none g _), fun ⟨a, b, c, d, e, count, hc, _⟩ => ?_⟩
      exact absurd ((good_iff list).mpr ⟨a, b, c, d, e, by omega⟩) g

end LeanBoot.Core.HashList
