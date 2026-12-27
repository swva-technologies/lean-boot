-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Fat
import LeanBoot.Spec.Fat
import LeanBoot.Memory.Refinement
import LeanBoot.Text.Refinement

/-!
# FAT volumes: reading the first sector

The core works out what the specification says, and what that accepts lies inside the volume.
-/

namespace LeanBoot.Spec.Fat

/-- What is known of an accepted volume of so many sectors. -/
structure Sound (blocks : Nat) (g : Geometry) : Prop where
  /-- An entry of the table has one of three sizes. -/
  bits : g.bits = 12 ∨ g.bits = 16 ∨ g.bits = 32
  /-- A sector has one of four. -/
  sector : g.sector ∈ sectorSizes
  /-- A cluster has sectors, and not too many. -/
  each : 0 < g.each ∧ g.each ≤ 128
  /-- There is a cluster. The numbers of clusters are below the marks. -/
  clusters : 0 < g.clusters ∧ g.clusters < 0xffffff5
  /-- FAT12 has few of them. -/
  few : g.bits = 12 → g.clusters < 4085
  /-- The table has an entry for each. -/
  covers : (g.clusters + 2) * g.bits ≤ g.tableSectors * g.sector * 8
  /-- What comes first ends before the root directory. -/
  table : g.tableStart + g.tableSectors ≤ g.rootStart
  /-- That ends where the clusters start. -/
  root : g.rootStart + g.rootSectors = g.dataStart
  /-- The clusters end inside the volume. -/
  data : g.dataStart + g.clusters * g.each ≤ blocks
  /-- Sectors are numbered with 32 bits. -/
  small : g.dataStart + g.clusters * g.each < 2 ^ 32
  /-- FAT32 has no fixed root directory, and the others have one. -/
  fixed : g.bits = 32 ↔ g.rootSectors = 0
  /-- It is not larger than other directories can be. -/
  rootMost : g.rootSectors * g.sector ≤ directoryMost

theorem mul_div_le (a b : Nat) : a / b * b ≤ a := Nat.div_mul_le_self a b

theorem of_some {α : Type} {c : Prop} [Decidable c] {x y : α}
    (h : (if c then some x else none) = some y) : c ∧ x = y := by
  by_cases g : c
  · rw [ite_eq_left g] at h; exact ⟨g, Option.some.inj h⟩
  · rw [ite_eq_right g] at h; cases h

theorem shape_sound {b : Bytes} {blocks fats size total rootSectors data : Nat} {g : Geometry}
    (h : shape b blocks fats size total rootSectors data = some g) (hs : b.size ∈ sectorSizes)
    (he : (b.byte 13).toNat ∈ clusterSizes) (ht : total < 2 ^ 32)
    (hd : data = b.little 14 2 + fats * size + rootSectors)
    (hr : rootSectors * b.size ≤ directoryMost) : Sound blocks g := by
  unfold shape at h
  obtain ⟨c, rfl⟩ := of_some h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := c
  have e : 0 < (b.byte 13).toNat ∧ (b.byte 13).toNat ≤ 128 := by
    generalize (b.byte 13).toNat = x at he
    simp only [clusterSizes, List.mem_cons, List.not_mem_nil, or_false] at he
    omega
  have m := mul_div_le (total - data) (b.byte 13).toNat
  generalize (total - data) / (b.byte 13).toNat = clusters at *
  generalize (if b.little 22 2 = 0 ∧ 128 ≤ b.little 40 2 % 256 then b.little 40 2 % 16 else 0) =
    active at *
  have a : (active + 1) * size ≤ fats * size := Nat.mul_le_mul_right _ c4
  rw [Nat.succ_mul] at a
  refine ⟨?_, hs, e, ⟨c3, ?_⟩, ?_, c6, ?_, hd.symm, ?_, ?_, ?_, hr⟩ <;> dsimp only
  · split
    · exact .inr (.inr rfl)
    · split <;> simp
  · split at c5 <;> omega
  · split
    · intro x; cases x
    · split
      · intro _; assumption
      · intro x; cases x
  · omega
  · omega
  · omega
  · by_cases z : b.little 22 2 = 0
    · rw [ite_eq_left z]; simp [(c7 z).1]
    · rw [ite_eq_right z]
      have := c8 z
      constructor
      · intro x; split at x <;> cases x
      · omega

theorem opened_sound {blocks : Nat} {b : Bytes} {g : Geometry} (h : opened blocks b = some g) :
    Sound blocks g ∧ g.sector = b.size := by
  unfold opened at h
  dsimp only at h
  split at h
  case isFalse => cases h
  next c =>
  refine ⟨shape_sound h c.1 c.2.2.2.1 ?_ rfl ?_, ?_⟩
  · have := LeanBoot.Core.little_lt b 4 32
    have := LeanBoot.Core.little_lt b 2 19
    split <;> omega
  · have := LeanBoot.Core.little_lt b 2 17
    refine Nat.le_trans (Nat.div_mul_le_self _ _) ?_
    show 32 * b.little 17 2 ≤ 2097152
    omega
  · unfold shape at h
    obtain ⟨-, rfl⟩ := of_some h
    rfl

end LeanBoot.Spec.Fat

namespace LeanBoot.Core.Fat

open LeanBoot.Spec.Fat (Geometry)

variable {n w : UInt64}

/-- Where everything is, as the words say. -/
noncomputable def geometry (m : Mem w) : Geometry where
  bits := (m.read 1).toNat
  sector := (m.read 2).toNat
  each := (m.read 3).toNat
  tableStart := (m.read 4).toNat
  tableSectors := (m.read 5).toNat
  rootStart := (m.read 6).toNat
  rootSectors := (m.read 7).toNat
  dataStart := (m.read 8).toNat
  clusters := (m.read 9).toNat
  root := (m.read 10).toNat

/-- What the words answer to the first sector. -/
noncomputable def accepted (m : Mem w) : Option Geometry :=
  if m.read 0 = 0 then some (geometry m) else none

theorem refused_did (m : Mem w) : accepted (m.put 0 1) = none := by
  unfold accepted
  rw [ite_eq_right (by simp)]

theorem record_did (m : Mem w)
    (bits sector each start size fixed rootSectors data clusters root : UInt64) :
    accepted (record m bits sector each start size fixed rootSectors data clusters root) =
      some ⟨bits.toNat, sector.toNat, each.toNat, start.toNat, size.toNat, fixed.toNat,
        rootSectors.toNat, data.toNat, clusters.toNat, root.toNat⟩ := by
  unfold accepted
  rw [ite_eq_left (by simp [record])]
  simp [geometry, record]

theorem pair_eq (t : Input n) (i : UInt64) (h : i.toNat + 2 ≤ 2 ^ 64) :
    (pair t i).toNat = t.view.little i.toNat 2 := half_eq t i h

theorem load_eq (t : Input n) (i : UInt64) (h : i.toNat + 4 ≤ 2 ^ 64) :
    (load t i).toNat = t.view.little i.toNat 4 := word_eq t i h

theorem ite_toNat {c c' : Prop} [Decidable c] [Decidable c'] (h : c ↔ c') (a b : UInt64) :
    (if c then a else b).toNat = if c' then a.toNat else b.toNat := by
  by_cases x : c
  · rw [ite_eq_left x, ite_eq_left (h.mp x)]
  · rw [ite_eq_right x, ite_eq_right (mt h.mpr x)]

theorem shape_did (t : Input n) (blocks fats size total rootSectors data : UInt64) (m : Mem w)
    (hn : n.toNat ≤ 4096) (hf : fats.toNat < 256) (hs : size.toNat < 4294967296)
    (ht : total.toNat < 4294967296) :
    accepted (shape t blocks fats size total rootSectors data m) =
      Spec.Fat.shape t.view blocks.toNat fats.toNat size.toNat total.toNat rootSectors.toNat
        data.toNat ∧ (shape t blocks fats size total rootSectors data m).rounds = m.rounds := by
  generalize hm : shape t blocks fats size total rootSectors data m = m'
  unfold shape at hm
  unfold Spec.Fat.shape
  dsimp only at hm ⊢
  have e13 : (t.at 13).toNat = (t.view.byte 13).toNat := at_eq t 13
  have e14 : (pair t 14).toNat = t.view.little 14 2 := pair_eq t 14 (by decide)
  have e22 : pair t 22 = 0 ↔ t.view.little 22 2 = 0 := by
    rw [← UInt64.toNat_inj, pair_eq t 22 (by decide)]; exact Iff.rfl
  have e40 : (pair t 40).toNat = t.view.little 40 2 := pair_eq t 40 (by decide)
  have e44 : (load t 44).toNat = t.view.little 44 4 := load_eq t 44 (by decide)
  have b14 : t.view.little 14 2 < 65536 := little_lt t.view 2 14
  have b44 : t.view.little 44 4 < 4294967296 := little_lt t.view 4 44
  have b13 := (t.view.byte 13).toNat_lt
  -- Each number of the core is the one of the specification.
  have ea : (if pair t 22 = 0 ∧ 128 ≤ pair t 40 % 256 then pair t 40 % 16 else 0).toNat =
      (if t.view.little 22 2 = 0 ∧ 128 ≤ t.view.little 40 2 % 256 then t.view.little 40 2 % 16
        else 0) := by
    have c : (pair t 22 = 0 ∧ 128 ≤ pair t 40 % 256) ↔
        (t.view.little 22 2 = 0 ∧ 128 ≤ t.view.little 40 2 % 256) := by
      rw [e22, UInt64.le_iff_toNat_le, UInt64.toNat_mod, e40]; exact Iff.rfl
    rw [ite_toNat c, UInt64.toNat_mod, e40]; rfl
  have ba : (if t.view.little 22 2 = 0 ∧ 128 ≤ t.view.little 40 2 % 256 then
      t.view.little 40 2 % 16 else 0) < 16 := by split <;> omega
  have er : (if pair t 22 = 0 then load t 44 else 0).toNat =
      (if t.view.little 22 2 = 0 then t.view.little 44 4 else 0) := by
    rw [ite_toNat e22, e44]; rfl
  generalize (if pair t 22 = 0 ∧ 128 ≤ pair t 40 % 256 then pair t 40 % 16 else 0) = active
    at ea hm
  generalize (if pair t 22 = 0 then load t 44 else 0) = root at er hm
  rw [← ea] at ba ⊢
  rw [← er]
  by_cases h2 : data.toNat ≤ total.toNat
  · have ec : ((total - data) / t.at 13).toNat =
        (total.toNat - data.toNat) / (t.view.byte 13).toNat := by
      rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h2), e13]
    have bc : (total.toNat - data.toNat) / (t.view.byte 13).toNat < 4294967296 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    generalize (total - data) / t.at 13 = clusters at ec hm
    rw [← ec] at bc ⊢
    have eb : (if pair t 22 = 0 then (32 : UInt64) else if clusters < 4085 then 12 else 16).toNat =
        (if t.view.little 22 2 = 0 then 32 else if clusters.toNat < 4085 then 12 else 16) := by
      rw [ite_toNat e22, ite_toNat (UInt64.lt_iff_toNat_lt (a := clusters) (b := 4085))]; rfl
    have bb : (if t.view.little 22 2 = 0 then 32 else if clusters.toNat < 4085 then 12 else 16) ≤
        32 := by
      by_cases z : t.view.little 22 2 = 0
      · rw [ite_eq_left z]; exact Nat.le_refl _
      · rw [ite_eq_right z]; split <;> omega
    have el : (if pair t 22 = 0 then (0xffffff5 : UInt64) else 65525).toNat =
        (if t.view.little 22 2 = 0 then 0xffffff5 else 65525) := by rw [ite_toNat e22]; rfl
    generalize (if pair t 22 = 0 then (32 : UInt64) else if clusters < 4085 then 12 else 16) = bits
      at eb hm
    generalize (if pair t 22 = 0 then (0xffffff5 : UInt64) else 65525) = limit at el hm
    rw [← eb] at bb ⊢
    rw [← el]
    have m1 : (clusters.toNat + 2) * bits.toNat ≤ 4294967298 * 32 :=
      Nat.mul_le_mul (by omega) bb
    have m2 : size.toNat * n.toNat ≤ 4294967296 * 4096 := Nat.mul_le_mul (by omega) hn
    have e1 : ((clusters + 2) * bits).toNat = (clusters.toNat + 2) * bits.toNat := by
      simp only [UInt64.toNat_mul, UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod]
      rw [Nat.mod_eq_of_lt (a := clusters.toNat + 2) (by omega)]; omega
    have e2 : (size * n * 8).toNat = size.toNat * n.toNat * 8 := by
      simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    have e3 : (clusters + 2).toNat = clusters.toNat + 2 := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    have c7 : (if pair t 22 = 0 then rootSectors = 0 ∧ 2 ≤ root ∧ root < clusters + 2
        else 0 < rootSectors) ↔ ((t.view.little 22 2 = 0 → rootSectors.toNat = 0 ∧
          2 ≤ root.toNat ∧ root.toNat < clusters.toNat + 2) ∧
          (¬ t.view.little 22 2 = 0 → 0 < rootSectors.toNat)) := by
      by_cases z : pair t 22 = 0
      · rw [ite_eq_left z, ← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, e3]
        have z' := e22.mp z
        exact ⟨fun h => ⟨fun _ => h, fun x => absurd z' x⟩, fun h => h.1 z'⟩
      · rw [ite_eq_right z, UInt64.lt_iff_toNat_lt]
        have z' := mt e22.mpr z
        exact ⟨fun h => ⟨fun x => absurd x z', fun _ => h⟩, fun h => h.2 z'⟩
    have c : (total ≤ blocks ∧ data ≤ total ∧ 0 < clusters ∧ active < fats ∧ clusters < limit ∧
        (clusters + 2) * bits ≤ size * n * 8 ∧
        (if pair t 22 = 0 then rootSectors = 0 ∧ 2 ≤ root ∧ root < clusters + 2
          else 0 < rootSectors)) ↔
        (total.toNat ≤ blocks.toNat ∧ data.toNat ≤ total.toNat ∧ 0 < clusters.toNat ∧
          active.toNat < fats.toNat ∧ clusters.toNat < limit.toNat ∧
          (clusters.toNat + 2) * bits.toNat ≤ size.toNat * t.view.size * 8 ∧
          (t.view.little 22 2 = 0 → rootSectors.toNat = 0 ∧ 2 ≤ root.toNat ∧
            root.toNat < clusters.toNat + 2) ∧ (¬ t.view.little 22 2 = 0 →
              0 < rootSectors.toNat)) := by
      rw [c7]
      simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, e1, e2]
      exact Iff.rfl
    by_cases g : (total ≤ blocks ∧ data ≤ total ∧ 0 < clusters ∧ active < fats ∧
        clusters < limit ∧ (clusters + 2) * bits ≤ size * n * 8 ∧
        (if pair t 22 = 0 then rootSectors = 0 ∧ 2 ≤ root ∧ root < clusters + 2
          else 0 < rootSectors))
    · rw [ite_eq_left g] at hm
      subst hm
      rw [ite_eq_left (c.mp g), record_did]
      have m3 : active.toNat * size.toNat ≤ 16 * 4294967296 :=
        Nat.mul_le_mul (by omega) (by omega)
      have m4 : fats.toNat * size.toNat ≤ 256 * 4294967296 :=
        Nat.mul_le_mul (by omega) (by omega)
      have r1 : (pair t 14 + active * size).toNat =
          t.view.little 14 2 + active.toNat * size.toNat := by
        simp only [UInt64.toNat_add, UInt64.toNat_mul, e14]; omega
      have r2 : (pair t 14 + fats * size).toNat =
          t.view.little 14 2 + fats.toNat * size.toNat := by
        simp only [UInt64.toNat_add, UInt64.toNat_mul, e14]; omega
      rw [r1, r2, e13]
      exact ⟨rfl, by simp [record]⟩
    · rw [ite_eq_right g] at hm
      subst hm
      rw [ite_eq_right (mt c.mpr g)]
      exact ⟨refused_did m, by simp⟩
  · rw [ite_eq_right (fun g => h2 (UInt64.le_iff_toNat_le.mp g.2.1))] at hm
    subst hm
    rw [ite_eq_right (fun g => h2 g.2.1)]
    exact ⟨refused_did m, by simp⟩

theorem sectorSize_iff (x : UInt64) :
    sectorSize x = true ↔ x.toNat ∈ Spec.Fat.sectorSizes := by
  simp only [sectorSize, Spec.Fat.sectorSizes, Bool.or_eq_true, decide_eq_true_eq,
    ← UInt64.toNat_inj, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
  exact Iff.rfl

theorem clusterSize_iff (x : UInt64) :
    clusterSize x = true ↔ x.toNat ∈ Spec.Fat.clusterSizes := by
  simp only [clusterSize, Spec.Fat.clusterSizes, Bool.or_eq_true, decide_eq_true_eq,
    ← UInt64.toNat_inj, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
  exact Iff.rfl

theorem sector_le {x : Nat} (h : x ∈ Spec.Fat.sectorSizes) : 512 ≤ x ∧ x ≤ 4096 := by
  simp only [Spec.Fat.sectorSizes, List.mem_cons, List.not_mem_nil, or_false] at h; omega

theorem open_did (t : Input n) (blocks : UInt64) (m : Mem w) :
    accepted (openVolume t blocks m) = Spec.Fat.opened blocks.toNat t.view ∧
      (openVolume t blocks m).rounds = m.rounds := by
  generalize hm : openVolume t blocks m = m'
  unfold openVolume at hm
  unfold Spec.Fat.opened
  dsimp only at hm ⊢
  have e11 : pair t 11 = n ↔ t.view.little 11 2 = t.view.size := by
    rw [← UInt64.toNat_inj, pair_eq t 11 (by decide)]; exact Iff.rfl
  have e510 : pair t 510 = 0xaa55 ↔ t.view.little 510 2 = 0xaa55 := by
    rw [← UInt64.toNat_inj, pair_eq t 510 (by decide)]; exact Iff.rfl
  have e13 : clusterSize (t.at 13) = true ↔ (t.view.byte 13).toNat ∈ Spec.Fat.clusterSizes := by
    rw [clusterSize_iff, at_eq t 13]; exact Iff.rfl
  have e14 : (pair t 14).toNat = t.view.little 14 2 := pair_eq t 14 (by decide)
  have e16 : (t.at 16).toNat = (t.view.byte 16).toNat := at_eq t 16
  have e17 : (pair t 17).toNat = t.view.little 17 2 := pair_eq t 17 (by decide)
  have e19 : (pair t 19).toNat = t.view.little 19 2 := pair_eq t 19 (by decide)
  have e22 : (pair t 22).toNat = t.view.little 22 2 := pair_eq t 22 (by decide)
  have b14 : t.view.little 14 2 < 65536 := little_lt t.view 2 14
  have b17 : t.view.little 17 2 < 65536 := little_lt t.view 2 17
  have b19 : t.view.little 19 2 < 65536 := little_lt t.view 2 19
  have b22 : t.view.little 22 2 < 65536 := little_lt t.view 2 22
  have b32 : t.view.little 32 4 < 4294967296 := little_lt t.view 4 32
  have b36 : t.view.little 36 4 < 4294967296 := little_lt t.view 4 36
  have b16 := (t.view.byte 16).toNat_lt
  have es : (if pair t 22 = 0 then load t 36 else pair t 22).toNat =
      (if t.view.little 22 2 = 0 then t.view.little 36 4 else t.view.little 22 2) := by
    rw [ite_toNat (c' := t.view.little 22 2 = 0) (by rw [← UInt64.toNat_inj, e22]; exact Iff.rfl),
      e22, load_eq t 36 (by decide)]; rfl
  have et : (if pair t 19 = 0 then load t 32 else pair t 19).toNat =
      (if t.view.little 19 2 = 0 then t.view.little 32 4 else t.view.little 19 2) := by
    rw [ite_toNat (c' := t.view.little 19 2 = 0) (by rw [← UInt64.toNat_inj, e19]; exact Iff.rfl),
      e19, load_eq t 32 (by decide)]; rfl
  have bs : (if t.view.little 22 2 = 0 then t.view.little 36 4 else t.view.little 22 2) <
      4294967296 := by split <;> omega
  have bt : (if t.view.little 19 2 = 0 then t.view.little 32 4 else t.view.little 19 2) <
      4294967296 := by split <;> omega
  have eb : (32 * pair t 17).toNat = 32 * t.view.little 17 2 := by
    simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, e17, Nat.reducePow, Nat.reduceMod]; omega
  generalize (if pair t 22 = 0 then load t 36 else pair t 22) = size at es hm
  generalize (if pair t 19 = 0 then load t 32 else pair t 19) = total at et hm
  generalize 32 * pair t 17 = bytes at eb hm
  rw [← es] at bs ⊢
  rw [← et] at bt ⊢
  rw [← eb]
  have c : (sectorSize n = true ∧ pair t 11 = n ∧ pair t 510 = 0xaa55 ∧
      clusterSize (t.at 13) = true ∧ 0 < pair t 14 ∧ bytes % n = 0) ↔
      (t.view.size ∈ Spec.Fat.sectorSizes ∧ t.view.little 11 2 = t.view.size ∧
        t.view.little 510 2 = 0xaa55 ∧ (t.view.byte 13).toNat ∈ Spec.Fat.clusterSizes ∧
        0 < t.view.little 14 2 ∧ bytes.toNat % t.view.size = 0) := by
    rw [sectorSize_iff, e11, e510, e13, UInt64.lt_iff_toNat_lt, e14, ← UInt64.toNat_inj,
      UInt64.toNat_mod]
    exact Iff.rfl
  by_cases g : sectorSize n = true ∧ pair t 11 = n ∧ pair t 510 = 0xaa55 ∧
      clusterSize (t.at 13) = true ∧ 0 < pair t 14 ∧ bytes % n = 0
  · rw [ite_eq_left g] at hm
    rw [ite_eq_left (c.mp g)]
    have hn := sector_le ((sectorSize_iff n).mp g.1)
    have d := shape_did t blocks (t.at 16) size total (bytes / n)
      (pair t 14 + t.at 16 * size + bytes / n) m hn.2 (by rw [e16]; exact b16) bs bt
    rw [hm] at d
    have m4 : (t.view.byte 16).toNat * size.toNat ≤ 256 * 4294967296 :=
      Nat.mul_le_mul (by omega) (by omega)
    have q : bytes.toNat / n.toNat ≤ bytes.toNat := Nat.div_le_self _ _
    have bb : bytes.toNat < 2097152 := by omega
    have ed : (pair t 14 + t.at 16 * size + bytes / n).toNat = t.view.little 14 2 +
        (t.view.byte 16).toNat * size.toNat + bytes.toNat / n.toNat := by
      have h1 : (t.at 16 * size).toNat = (t.view.byte 16).toNat * size.toNat := by
        rw [UInt64.toNat_mul, e16, Nat.mod_eq_of_lt (by omega)]
      have h2 : (pair t 14 + t.at 16 * size).toNat =
          t.view.little 14 2 + (t.view.byte 16).toNat * size.toNat := by
        rw [UInt64.toNat_add, h1, e14, Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_add, h2, UInt64.toNat_div, Nat.mod_eq_of_lt (by omega)]
    rw [ed, e16, UInt64.toNat_div] at d
    exact d
  · rw [ite_eq_right g] at hm
    subst hm
    rw [ite_eq_right (mt c.mpr g)]
    exact ⟨refused_did m, by simp⟩

end LeanBoot.Core.Fat
