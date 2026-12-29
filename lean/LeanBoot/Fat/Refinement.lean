-- SPDX-License-Identifier: MIT
import LeanBoot.DeviceTree.Refinement.Linked
import LeanBoot.Fat.Impl
import LeanBoot.Fat.Spec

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

/-!
# FAT volumes: following a chain

Each round of the core's loop does one step of the specification, and no number of the core
wraps round.
-/

namespace LeanBoot.Core.Fat

open LeanBoot.Spec.Fat (Geometry Walk Run Next Sound window)

variable {n w : UInt64}

/-- How far a chain was followed, as the words say. -/
noncomputable def walk (m : Mem w) : Walk where
  directory := m.read 11 = 1
  cluster := (m.read 12).toNat
  index := (m.read 13).toNat
  first := (m.read 14).toNat
  from_ := (m.read 15).toNat
  to := (m.read 16).toNat
  finished := m.read 17 = 1

/-- What the words answer about a chain. -/
noncomputable def answer (m : Mem w) : Next :=
  if m.read 0 = 0 then
    .run ⟨(m.read 18).toNat, (m.read 19).toNat, (m.read 20).toNat, (m.read 21).toNat⟩ (walk m)
  else if m.read 0 = 1 then
    .table (m.read 18).toNat (m.read 19).toNat (m.read 20).toNat (walk m)
  else if m.read 0 = 2 then .finished (walk m)
  else .refused

/-- What keeps the core's numbers from wrapping round. -/
structure Steady (g : Geometry) (k : Walk) : Prop where
  /-- Clusters are numbers of 32 bits. -/
  cluster : k.cluster < 4294967296
  /-- The first of the run too. -/
  first : k.first < 4294967296
  /-- It was looked at before, unless the run is new. -/
  run : k.first = k.cluster ∨ 2 ≤ k.first
  /-- The place is one that a file can have. -/
  place : k.index * g.cluster < 4294967296
  /-- Something is left to read of a file. -/
  file : k.directory = false → k.from_ < k.to ∧ k.to < 4294967296
  /-- Of a directory everything before the run was read. -/
  tree : k.directory = true → k.from_ ≤ k.index * g.cluster

/-- What two of the numbers of an accepted volume give. -/
theorem sound_sizes {blocks : Nat} {g : Geometry} (s : Sound blocks g) :
    512 ≤ g.sector ∧ g.sector ≤ 4096 ∧ 512 ≤ g.cluster ∧ g.cluster ≤ 524288 ∧
      window / g.sector * g.sector = window := by
  have h := s.sector
  have l := sector_le h
  have m1 : 1 * g.sector ≤ g.each * g.sector := Nat.mul_le_mul_right _ s.each.1
  have m2 : g.each * g.sector ≤ 128 * 4096 := Nat.mul_le_mul s.each.2 l.2
  refine ⟨l.1, l.2, ?_, m2, ?_⟩
  · unfold Geometry.cluster; omega
  · simp only [Spec.Fat.sectorSizes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> rw [h] <;> rfl

/-! ## One entry of the table -/

theorem entry_did (t : Input n) (g : Geometry) (bits cluster place : UInt64)
    (hb : bits.toNat = g.bits) (h : place.toNat < 8192) :
    (entry t bits cluster place).toNat = g.entry cluster.toNat t.view place.toNat := by
  have c1 : bits = 32 ↔ g.bits = 32 := by rw [← hb, ← UInt64.toNat_inj]; exact Iff.rfl
  have c2 : bits = 16 ↔ g.bits = 16 := by rw [← hb, ← UInt64.toNat_inj]; exact Iff.rfl
  have c3 : cluster % 2 = 1 ↔ cluster.toNat % 2 = 1 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod]; exact Iff.rfl
  have e2 : (pair t place).toNat = t.view.little place.toNat 2 := pair_eq t place (by omega)
  have e4 : (load t place).toNat = t.view.little place.toNat 4 := load_eq t place (by omega)
  unfold entry Geometry.entry
  rw [ite_toNat c1, ite_toNat c2, ite_toNat c3, UInt64.toNat_div, UInt64.toNat_mod,
    UInt64.toNat_and, e2, e4]
  show (if _ then t.view.little place.toNat 4 &&& (2 ^ 28 - 1) else _) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem entry_lt (g : Geometry) (cluster : Nat) (b : Bytes) (place : Nat) :
    g.entry cluster b place < 4294967296 := by
  have b2 : b.little place 2 < 65536 := little_lt b 2 place
  unfold Geometry.entry
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem mark_did (g : Geometry) (bits next : UInt64) (hb : bits.toNat = g.bits) :
    mark bits ≤ next ↔ g.isEnd next.toNat = true := by
  have c1 : bits = 32 ↔ g.bits = 32 := by rw [← hb, ← UInt64.toNat_inj]; exact Iff.rfl
  have c2 : bits = 16 ↔ g.bits = 16 := by rw [← hb, ← UInt64.toNat_inj]; exact Iff.rfl
  unfold mark Geometry.isEnd
  rw [UInt64.le_iff_toNat_le, ite_toNat c1, ite_toNat c2, decide_eq_true_iff]
  exact Iff.rfl

/-! ## The parts of an answer -/

/-- Only the answer changed. -/
structure Same (m m' : Mem w) : Prop where
  /-- What is known of the volume stays. -/
  geometry : geometry m' = geometry m
  /-- No round was counted. -/
  rounds : m'.rounds = m.rounds

theorem move_did (m : Mem w) (cluster index first from_ finished : UInt64) :
    walk (move m cluster index first from_ finished) =
      { walk m with
        cluster := cluster.toNat, index := index.toNat, first := first.toNat,
        from_ := from_.toNat, finished := finished = 1 } ∧
    Same m (move m cluster index first from_ finished) ∧
    (∀ j, j = 0 ∨ 18 ≤ j → (move m cluster index first from_ finished).read j = m.read j) := by
  refine ⟨by simp [walk, move], ⟨by simp [geometry, move], by simp [move]⟩, fun j hj => ?_⟩
  simp only [move, Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

theorem run_did {blocks : Nat} {m : Mem w} (s : Sound blocks (geometry m))
    {to : UInt64} (h1 : 2 ≤ (walk m).first) (h2 : (walk m).first < 4294967296)
    (h3 : (walk m).from_ < to.toNat) (h4 : to.toNat < 4300000000) :
    (run m to).read 0 = 0 ∧
    (⟨((run m to).read 18).toNat, ((run m to).read 19).toNat, ((run m to).read 20).toNat,
      ((run m to).read 21).toNat⟩ : Run) = (geometry m).run (walk m) to.toNat ∧
    walk (run m to) = walk m ∧ Same m (run m to) := by
  obtain ⟨l1, l2, l3, l4, -⟩ := sound_sizes s
  have small := s.small
  have each := s.each
  have r : ∀ x : UInt64, x.toNat < 2 ^ 64 := fun x => x.toNat_lt
  have m1 : ((walk m).first - 2) * (geometry m).each ≤ 4294967296 * 128 :=
    Nat.mul_le_mul (by omega) each.2
  have m2 : (walk m).from_ % (geometry m).cluster / (geometry m).sector ≤ 4300000000 :=
    Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (Nat.mod_le _ _) (by omega))
  have m3 : (walk m).from_ % (geometry m).sector < (geometry m).sector :=
    Nat.mod_lt _ (by omega)
  have d1 : (geometry m).dataStart < 4294967296 := by omega
  unfold Geometry.run
  -- From here on the words have names.
  have g2 : (m.read 2).toNat = (geometry m).sector := rfl
  have g3 : (m.read 3).toNat = (geometry m).each := rfl
  have g8 : (m.read 8).toNat = (geometry m).dataStart := rfl
  have g14 : (m.read 14).toNat = (walk m).first := rfl
  have g15 : (m.read 15).toNat = (walk m).from_ := rfl
  have gc : (geometry m).cluster = (geometry m).each * (geometry m).sector := rfl
  have w1 : (m.read 14 - 2).toNat = (walk m).first - 2 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [g14]; exact h1)), g14]; rfl
  have w2 : ((m.read 14 - 2) * m.read 3).toNat =
      ((walk m).first - 2) * (geometry m).each := by
    rw [UInt64.toNat_mul, w1, g3, Nat.mod_eq_of_lt (by omega)]
  have w3 : (m.read 3 * m.read 2).toNat = (geometry m).cluster := by
    rw [UInt64.toNat_mul, g3, g2, ← gc, Nat.mod_eq_of_lt (by omega)]
  have w4 : (m.read 15 % (m.read 3 * m.read 2) / m.read 2).toNat =
      (walk m).from_ % (geometry m).cluster / (geometry m).sector := by
    rw [UInt64.toNat_div, UInt64.toNat_mod, w3, g2, g15]
  have w5 : (m.read 8 + (m.read 14 - 2) * m.read 3).toNat =
      (geometry m).dataStart + ((walk m).first - 2) * (geometry m).each := by
    rw [UInt64.toNat_add, w2, g8, Nat.mod_eq_of_lt (by omega)]
  have w6 : (m.read 8 + (m.read 14 - 2) * m.read 3 +
      m.read 15 % (m.read 3 * m.read 2) / m.read 2).toNat =
      (geometry m).dataStart + ((walk m).first - 2) * (geometry m).each +
        (walk m).from_ % (geometry m).cluster / (geometry m).sector := by
    rw [UInt64.toNat_add, w5, w4, Nat.mod_eq_of_lt (by omega)]
  have w7 : (to - m.read 15).toNat = to.toNat - (walk m).from_ := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [g15]; omega)), g15]
  have w8 : (m.read 15 % m.read 2).toNat = (walk m).from_ % (geometry m).sector := by
    rw [UInt64.toNat_mod, g2, g15]
  have w9 : (m.read 15 % m.read 2 + (to - m.read 15) + m.read 2 - 1).toNat =
      (walk m).from_ % (geometry m).sector + (to.toNat - (walk m).from_) +
        (geometry m).sector - 1 := by
    have a : (m.read 15 % m.read 2 + (to - m.read 15) + m.read 2).toNat =
        (walk m).from_ % (geometry m).sector + (to.toNat - (walk m).from_) +
          (geometry m).sector := by
      rw [UInt64.toNat_add, UInt64.toNat_add, w8, w7, g2,
        Nat.mod_eq_of_lt (a := _ + (to.toNat - _)) (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
      (by rw [a, UInt64.toNat_one]; omega)), a]; rfl
  refine ⟨by simp [run], ?_, by simp [walk, run], ⟨by simp [geometry, run], by simp [run]⟩⟩
  simp only [run, Mem.word_eq, Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.reduceEqDiff, ite_true, ite_false]
  rw [w6, UInt64.toNat_div, w9, g2, w8, w7]

theorem ask_did {blocks : Nat} {m : Mem w} (s : Sound blocks (geometry m)) {number : UInt64}
    (h : number.toNat * window < (geometry m).tableSectors * (geometry m).sector) :
    (ask m number).read 0 = 1 ∧
    ((ask m number).read 18).toNat = number.toNat ∧
    ((ask m number).read 19).toNat = (geometry m).tableStart +
      number.toNat * (window / (geometry m).sector) ∧
    ((ask m number).read 20).toNat = min (window / (geometry m).sector)
      ((geometry m).tableSectors - number.toNat * (window / (geometry m).sector)) ∧
    walk (ask m number) = walk m ∧ Same m (ask m number) := by
  obtain ⟨l1, l2, -, -, l5⟩ := sound_sizes s
  have small := s.small
  have table := s.table
  have root := s.root
  have g2 : (m.read 2).toNat = (geometry m).sector := rfl
  have g4 : (m.read 4).toNat = (geometry m).tableStart := rfl
  have g5 : (m.read 5).toNat = (geometry m).tableSectors := rfl
  have w1 : (8192 / m.read 2).toNat = window / (geometry m).sector := by
    rw [UInt64.toNat_div, g2]; rfl
  have lt : number.toNat * (window / (geometry m).sector) < (geometry m).tableSectors := by
    refine Nat.lt_of_mul_lt_mul_right (a := (geometry m).sector) ?_
    rw [Nat.mul_assoc, l5]; exact h
  have w2 : (number * (8192 / m.read 2)).toNat =
      number.toNat * (window / (geometry m).sector) := by
    rw [UInt64.toNat_mul, w1, Nat.mod_eq_of_lt (by omega)]
  have w3 : (m.read 5 - number * (8192 / m.read 2)).toNat =
      (geometry m).tableSectors - number.toNat * (window / (geometry m).sector) := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [w2, g5]; omega)), w2, g5]
  have w4 : (m.read 4 + number * (8192 / m.read 2)).toNat = (geometry m).tableStart +
      number.toNat * (window / (geometry m).sector) := by
    rw [UInt64.toNat_add, w2, g4, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by simp [ask], by simp [ask], ?_, ?_, by simp [walk, ask],
    ⟨by simp [geometry, ask], by simp [ask]⟩⟩
  · simp only [ask, Mem.word_eq, Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      Nat.reduceEqDiff, ite_true, ite_false]
    exact w4
  · simp only [ask, Mem.word_eq, Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      ite_true]
    rw [ite_toNat UInt64.le_iff_toNat_le, w1, w3]
    split <;> omega

/-! ## One round -/

/-- What a round leaves behind, if it is to answer `total`. -/
def Looked (m : Mem w) (rest : Walk → Next) (total : Next) : Round w → Prop
  | .again _ m' => Same m m' ∧ m'.read 0 = 3 ∧
      ((walk m').finished = false → Steady (geometry m) (walk m')) ∧ rest (walk m') = total
  | .stop m' => Same m m' ∧ answer m' = total ∧
      ((walk m').finished = false → m'.read 0 ≠ 3 → Steady (geometry m) (walk m'))

theorem link_did {blocks : Nat} {m : Mem w} (s : Sound blocks (geometry m)) (h0 : m.read 0 = 3)
    (st : Steady (geometry m) (walk m)) (hf : (walk m).finished = false)
    (h2 : 2 ≤ (walk m).cluster) {cluster index stop next : UInt64}
    (ec : cluster.toNat = (walk m).cluster) (ei : index.toNat = (walk m).index)
    (es : stop.toNat = ((walk m).index + 1) * (geometry m).cluster)
    (hn : next.toNat < 4294967296) (hl : stop.toNat < 4294967296)
    (more : (walk m).directory = false → stop.toNat < (walk m).to) (rest : Walk → Next) :
    Looked m rest (
      if (walk m).directory ∧ (geometry m).isEnd next.toNat then
        .run ((geometry m).run (walk m) stop.toNat)
          { walk m with from_ := stop.toNat, first := (walk m).cluster, finished := true }
      else if stop.toNat ≤ (walk m).from_ then
        rest { walk m with
          cluster := next.toNat, index := (walk m).index + 1, first := next.toNat }
      else if next.toNat = (walk m).cluster + 1 then
        rest { walk m with cluster := next.toNat, index := (walk m).index + 1 }
      else .run ((geometry m).run (walk m) stop.toNat) { walk m with
          cluster := next.toNat, index := (walk m).index + 1, first := next.toNat,
          from_ := stop.toNat }) (link m cluster index stop next) := by
  obtain ⟨-, -, l3, l4, -⟩ := sound_sizes s
  have g15 : (m.read 15).toNat = (walk m).from_ := rfl
  have g14 : (m.read 14).toNat = (walk m).first := rfl
  have b14 := st.first
  have hr : 2 ≤ (walk m).first := by rcases st.run with r | r <;> omega
  have hs : ((walk m).index + 1) * (geometry m).cluster =
      (walk m).index * (geometry m).cluster + (geometry m).cluster := Nat.succ_mul _ _
  have place := st.place
  have hi : (walk m).index ≤ (walk m).index * (geometry m).cluster :=
    Nat.le_mul_of_pos_right _ (by omega)
  have ei' : (index + 1).toNat = (walk m).index + 1 := by
    rw [UInt64.toNat_add, ei, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have c1 : (m.word 11 = 1 ∧ mark (m.word 1) ≤ next) ↔
      ((walk m).directory = true ∧ (geometry m).isEnd next.toNat = true) := by
    rw [mark_did (geometry m) (m.word 1) next (by rw [Mem.word_eq]; rfl)]
    simp [walk]
  have c2 : stop ≤ m.word 15 ↔ stop.toNat ≤ (walk m).from_ := by
    rw [UInt64.le_iff_toNat_le, Mem.word_eq]; exact Iff.rfl
  have c3 : next = cluster + 1 ↔ next.toNat = (walk m).cluster + 1 := by
    have := st.cluster
    rw [← UInt64.toNat_inj, UInt64.toNat_add, ec, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  -- What stays true of the place after the next link.
  have on : ∀ {f p : Nat}, f < 4294967296 → (f = next.toNat ∨ 2 ≤ f) →
      ((walk m).directory = false → p < (walk m).to) →
      ((walk m).directory = true → p ≤ stop.toNat) →
      Steady (geometry m) { walk m with
        cluster := next.toNat, index := (walk m).index + 1, first := f, from_ := p } :=
    fun a b c d =>
    ⟨hn, a, b, by rw [← es]; exact hl, fun x => ⟨c x, (st.file x).2⟩, fun x => by
      rw [← es]; exact d x⟩
  unfold link
  by_cases a : m.word 11 = 1 ∧ mark (m.word 1) ≤ next
  · rw [ite_eq_left a, ite_eq_left (c1.mp a)]
    have dir := (c1.mp a).1
    have lt : (walk m).from_ < stop.toNat := by have := st.tree dir; omega
    obtain ⟨r0, r1, r2, r3⟩ := run_did s (to := stop) hr b14 lt (by omega)
    obtain ⟨v0, v1, v2⟩ := move_did (run m stop) cluster index cluster stop 1
    refine ⟨⟨v1.geometry.trans r3.geometry, v1.rounds.trans r3.rounds⟩, ?_, ?_⟩
    · unfold answer
      rw [v2 0 (.inl rfl), ite_eq_left r0, v2 18 (.inr (by decide)), v2 19 (.inr (by decide)),
        v2 20 (.inr (by decide)), v2 21 (.inr (by decide)), r1, v0, r2]
      simp [ec, ei]
    · rw [v0]; intro x; simp at x
  · rw [ite_eq_right a, ite_eq_right (mt c1.mpr a)]
    by_cases b : stop ≤ m.word 15
    · rw [ite_eq_left b, ite_eq_left (c2.mp b)]
      obtain ⟨v0, v1, v2⟩ := move_did m next (index + 1) next (m.word 15) 0
      have e : walk (move m next (index + 1) next (m.word 15) 0) = { walk m with
          cluster := next.toNat, index := (walk m).index + 1, first := next.toNat } := by
        rw [v0, ei', Mem.word_eq]; simp [hf]; rfl
      refine ⟨v1, (v2 0 (.inl rfl)).trans h0, fun _ => ?_, by rw [e]⟩
      rw [e]
      exact on hn (.inl rfl) (fun x => (st.file x).1) (fun x => by have := st.tree x; omega)
    · rw [ite_eq_right b, ite_eq_right (mt c2.mpr b)]
      have b' := mt c2.mpr b
      by_cases c : next = cluster + 1
      · rw [ite_eq_left c, ite_eq_left (c3.mp c)]
        obtain ⟨v0, v1, v2⟩ := move_did m next (index + 1) (m.word 14) (m.word 15) 0
        have e : walk (move m next (index + 1) (m.word 14) (m.word 15) 0) = { walk m with
            cluster := next.toNat, index := (walk m).index + 1 } := by
          rw [v0, ei', Mem.word_eq, Mem.word_eq]; simp [hf]; exact ⟨rfl, rfl⟩
        refine ⟨v1, (v2 0 (.inl rfl)).trans h0, fun _ => ?_, by rw [e]⟩
        rw [e]
        exact on b14 (.inr hr) (fun x => (st.file x).1) (fun x => by have := st.tree x; omega)
      · rw [ite_eq_right c, ite_eq_right (mt c3.mpr c)]
        obtain ⟨r0, r1, r2, r3⟩ := run_did s (to := stop) hr b14 (by omega) (by omega)
        obtain ⟨v0, v1, v2⟩ := move_did (run m stop) next (index + 1) next stop 0
        have e : walk (move (run m stop) next (index + 1) next stop 0) = { walk m with
            cluster := next.toNat, index := (walk m).index + 1, first := next.toNat,
            from_ := stop.toNat } := by
          rw [v0, ei', r2]; simp [hf]
        refine ⟨⟨v1.geometry.trans r3.geometry, v1.rounds.trans r3.rounds⟩, ?_, fun _ _ => ?_⟩
        · unfold answer
          rw [v2 0 (.inl rfl), ite_eq_left r0, v2 18 (.inr (by decide)),
            v2 19 (.inr (by decide)), v2 20 (.inr (by decide)), v2 21 (.inr (by decide)), r1, e]
        · rw [e]
          exact on hn (.inl rfl) more (fun _ => Nat.le_refl _)

theorem look_did (t : Input n) (number : UInt64) {blocks : Nat} {m : Mem w}
    (s : Sound blocks (geometry m)) (h0 : m.read 0 = 3)
    (st : (walk m).finished = false → Steady (geometry m) (walk m)) (most : Nat) :
    Looked m ((geometry m).follow number.toNat t.view most)
      ((geometry m).follow number.toNat t.view (most + 1) (walk m)) (look t number m) := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := sound_sizes s
  rw [Geometry.follow]
  unfold look
  dsimp only
  have c0 : m.word 17 = 1 ↔ (walk m).finished = true := by simp [walk]
  by_cases f : m.word 17 = 1
  · rw [ite_eq_left f, ite_eq_left (c0.mp f)]
    have e : walk (m.put 0 2) = walk m := by simp [walk]
    refine ⟨⟨by simp [geometry], by simp⟩, ?_, fun x => ?_⟩
    · unfold answer
      rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left (by simp), e]
    · rw [e, c0.mp f] at x; cases x
  rw [ite_eq_right f, ite_eq_right (mt c0.mpr f)]
  have hf : (walk m).finished = false := Bool.eq_false_iff.mpr (mt c0.mpr f)
  have st := st hf
  have stays : Looked m ((geometry m).follow number.toNat t.view most) .refused (.stop m) := by
    refine ⟨⟨rfl, rfl⟩, ?_, fun _ x => absurd h0 x⟩
    unfold answer
    rw [h0]; rfl
  have g9 : (m.word 9).toNat = (geometry m).clusters := by rw [Mem.word_eq]; rfl
  have g12 : (m.word 12).toNat = (walk m).cluster := by rw [Mem.word_eq]; rfl
  have g13 : (m.word 13).toNat = (walk m).index := by rw [Mem.word_eq]; rfl
  have g16 : (m.word 16).toNat = (walk m).to := by rw [Mem.word_eq]; rfl
  have g1 : (m.word 1).toNat = (geometry m).bits := by rw [Mem.word_eq]; rfl
  have hc := s.clusters
  have c1 : (m.word 12 < 2 ∨ m.word 9 + 2 ≤ m.word 12) ↔
      ((walk m).cluster < 2 ∨ (geometry m).clusters + 2 ≤ (walk m).cluster) := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_add, g9, g12]
    show _ ∨ ((geometry m).clusters + 2) % 2 ^ 64 ≤ _ ↔ _
    rw [Nat.mod_eq_of_lt (by omega)]; exact Iff.rfl
  by_cases g : m.word 12 < 2 ∨ m.word 9 + 2 ≤ m.word 12
  · rw [ite_eq_left g, ite_eq_left (c1.mp g)]; exact stays
  rw [ite_eq_right g, ite_eq_right (mt c1.mpr g)]
  have g' := mt c1.mpr g
  rw [not_or, Nat.not_lt, Nat.not_le] at g'
  have hs : ((walk m).index + 1) * (geometry m).cluster =
      (walk m).index * (geometry m).cluster + (geometry m).cluster := Nat.succ_mul _ _
  have place := st.place
  have hi : (walk m).index ≤ (walk m).index * (geometry m).cluster :=
    Nat.le_mul_of_pos_right _ (by omega)
  have es : ((m.word 13 + 1) * (m.word 3 * m.word 2)).toNat =
      ((walk m).index + 1) * (geometry m).cluster := by
    have e1 : (m.word 3 * m.word 2).toNat = (geometry m).cluster := by
      rw [UInt64.toNat_mul, Mem.word_eq, Mem.word_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt l4 (by decide))
    have e2 : (m.word 13 + 1).toNat = (walk m).index + 1 := by
      rw [UInt64.toNat_add, g13, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_mul, e1, e2, Nat.mod_eq_of_lt (by omega)]
  generalize (m.word 13 + 1) * (m.word 3 * m.word 2) = stop at es
  have c2 : (m.word 11 = 1 ∧ 2097152 < stop) ↔ ((walk m).directory = true ∧
      Spec.Fat.directoryMost < ((walk m).index + 1) * (geometry m).cluster) := by
    rw [UInt64.lt_iff_toNat_lt, es]
    simp only [walk, Mem.word_eq, decide_eq_true_eq]
    exact Iff.rfl
  by_cases d : m.word 11 = 1 ∧ 2097152 < stop
  · rw [ite_eq_left d, ite_eq_left (c2.mp d)]; exact stays
  rw [ite_eq_right d, ite_eq_right (mt c2.mpr d)]
  have d' := mt c2.mpr d
  have c3 : (m.word 11 ≠ 1 ∧ m.word 16 ≤ stop) ↔ (¬ (walk m).directory = true ∧
      (walk m).to ≤ ((walk m).index + 1) * (geometry m).cluster) := by
    rw [UInt64.le_iff_toNat_le, es, g16]
    simp only [walk, Mem.word_eq, decide_eq_true_eq]
    exact Iff.rfl
  by_cases l : m.word 11 ≠ 1 ∧ m.word 16 ≤ stop
  · rw [ite_eq_left l, ite_eq_left (c3.mp l)]
    have dir : (walk m).directory = false := Bool.eq_false_iff.mpr (c3.mp l).1
    have fl := st.file dir
    have hr : 2 ≤ (walk m).first := by rcases st.run with r | r <;> omega
    obtain ⟨r0, r1, r2, r3⟩ := run_did s (to := m.word 16) hr st.first (by rw [g16]; exact fl.1)
      (by rw [g16]; omega)
    obtain ⟨v0, v1, v2⟩ := move_did (run m (m.word 16)) (m.word 12) (m.word 13) (m.word 12)
      (m.word 16) 1
    refine ⟨⟨v1.geometry.trans r3.geometry, v1.rounds.trans r3.rounds⟩, ?_, ?_⟩
    · unfold answer
      rw [v2 0 (.inl rfl), ite_eq_left r0, v2 18 (.inr (by decide)), v2 19 (.inr (by decide)),
        v2 20 (.inr (by decide)), v2 21 (.inr (by decide)), r1, v0, r2, g12, g13, g16]
      simp
    · rw [v0]; intro x; simp at x
  rw [ite_eq_right l, ite_eq_right (mt c3.mpr l)]
  have l' := mt c3.mpr l
  have b32 : (geometry m).bits ≤ 32 := by rcases s.bits with b | b | b <;> omega
  have mul : (walk m).cluster * (geometry m).bits ≤ 4294967296 * 32 :=
    Nat.mul_le_mul (Nat.le_of_lt st.cluster) b32
  have ep : (m.word 12 * m.word 1 / 8).toNat = (geometry m).at_ (walk m).cluster := by
    rw [UInt64.toNat_div, UInt64.toNat_mul, g12, g1, Nat.mod_eq_of_lt (by omega)]; rfl
  generalize m.word 12 * m.word 1 / 8 = p at ep
  rw [← ep]
  have c4 : p / 8192 ≠ number ↔ p.toNat / window ≠ number.toNat := by
    rw [Ne, Ne, ← UInt64.toNat_inj, UInt64.toNat_div]; exact Iff.rfl
  by_cases a : p / 8192 ≠ number
  · rw [ite_eq_left a, ite_eq_left (c4.mp a)]
    have epw : (p / 8192).toNat = p.toNat / window := UInt64.toNat_div _ _
    have inside : (p / 8192).toNat * window < (geometry m).tableSectors * (geometry m).sector := by
      rw [epw]
      refine Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) ?_
      rw [ep]
      unfold Geometry.at_
      refine Nat.div_lt_of_lt_mul ?_
      rw [Nat.mul_comm 8]
      refine Nat.lt_of_lt_of_le ?_ s.covers
      exact Nat.mul_lt_mul_of_pos_right g'.2 (by rcases s.bits with b | b | b <;> omega)
    obtain ⟨r0, r1, r2, r3, r4, r5⟩ := ask_did s inside
    refine ⟨r5, ?_, fun _ _ => by rw [r4]; exact st⟩
    unfold answer
    rw [r0, ite_eq_right (by decide), ite_eq_left rfl, r1, r2, r3, r4, epw]
  · rw [ite_eq_right a, ite_eq_right (mt c4.mpr a)]
    have em : (p % 8192).toNat = p.toNat % window := UInt64.toNat_mod _ _
    have en : (entry t (m.word 1) (m.word 12) (p % 8192)).toNat =
        (geometry m).entry (walk m).cluster t.view (p.toNat % window) := by
      rw [entry_did t (geometry m) _ _ _ g1 (by rw [em]; exact Nat.mod_lt _ (by decide)), g12, em]
    have := link_did s h0 st hf g'.1 (next := entry t (m.word 1) (m.word 12) (p % 8192)) g12 g13 es
      (by rw [en]; exact entry_lt _ _ _ _) (by
        rw [es]
        by_cases dir : (walk m).directory = true
        · have : ¬ Spec.Fat.directoryMost < ((walk m).index + 1) * (geometry m).cluster :=
            fun x => d' ⟨dir, x⟩
          have e : Spec.Fat.directoryMost = 2097152 := rfl
          omega
        · have : ¬ (walk m).to ≤ ((walk m).index + 1) * (geometry m).cluster :=
            fun x => l' ⟨dir, x⟩
          have := (st.file (Bool.eq_false_iff.mpr dir)).2
          omega)
      (fun dir => by
        rw [es]
        exact Nat.not_le.mp fun x => l' ⟨by rw [dir]; decide, x⟩)
      ((geometry m).follow number.toNat t.view most)
    rw [en, es] at this
    exact this

/-- What a call to follow a chain does. -/
theorem follow_did (t : Input n) (number : UInt64) {blocks : Nat} {m : Mem w}
    (s : Sound blocks (geometry m))
    (st : (walk m).finished = false → Steady (geometry m) (walk m)) :
    answer (follow t number m) =
      (geometry m).follow number.toNat t.view Spec.Fat.links (walk m) ∧
    geometry (follow t number m) = geometry m ∧
    ((walk (follow t number m)).finished = false → answer (follow t number m) ≠ .refused →
      Steady (geometry m) (walk (follow t number m))) ∧
    (follow t number m).rounds ≤ m.rounds + Spec.Fat.links := by
  have e0 : geometry (m.put 0 3) = geometry m := by simp [geometry]
  have e1 : walk (m.put 0 3) = walk m := by simp [walk]
  have refused : ∀ {m' : Mem w}, m'.read 0 = 3 → answer m' = .refused := fun h => by
    unfold answer; rw [h]; rfl
  unfold follow
  refine loop_rule
    (P := fun left _ m' => geometry m' = geometry m ∧ m'.read 0 = 3 ∧
      ((walk m').finished = false → Steady (geometry m) (walk m')) ∧
      (geometry m).follow number.toNat t.view left (walk m') =
        (geometry m).follow number.toNat t.view Spec.Fat.links (walk m) ∧
      m'.rounds + left = m.rounds + Spec.Fat.links)
    (Q := fun m' => answer m' =
        (geometry m).follow number.toNat t.view Spec.Fat.links (walk m) ∧
      geometry m' = geometry m ∧
      ((walk m').finished = false → answer m' ≠ .refused → Steady (geometry m) (walk m')) ∧
      m'.rounds ≤ m.rounds + Spec.Fat.links)
    ?_ ?_ ⟨e0, by simp, by rw [e1]; exact st, by rw [e1]; rfl, by simp; rfl⟩
  · intro left x m' ⟨h1, h2, h3, h4, h5⟩
    have t1 : geometry m'.tick = geometry m := h1
    have d := look_did t number (m := m'.tick) (by rw [t1]; exact s) h2 (by rw [t1]; exact h3) left
    rw [t1] at d
    have t2 : walk m'.tick = walk m' := rfl
    rw [t2, h4] at d
    generalize look t number m'.tick = r at d
    cases r with
    | again y m2 =>
      obtain ⟨a, b, c, e⟩ := d
      rw [t1] at c
      refine ⟨a.geometry.trans t1, b, c, e, ?_⟩
      have := a.rounds
      rw [Mem.rounds_tick] at this
      omega
    | stop m2 =>
      obtain ⟨a, b, c⟩ := d
      rw [t1] at c
      refine ⟨b, a.geometry.trans t1, fun x y => c x fun z => y (refused z), ?_⟩
      have := a.rounds
      rw [Mem.rounds_tick] at this
      omega
  · intro x m' ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(refused h2).trans h4, h1, fun _ y => absurd (refused h2) y, by omega⟩

end LeanBoot.Core.Fat

/-!
# FAT volumes: the linked calls

`opener` is the linked call that reads the first sector, and `follower` the ones that read files
and directories after it, each beside its specification.
-/

namespace LeanBoot.Core.Fat

variable {w : UInt64}

open LeanBoot.Core.DeviceTree (bytes input input_view)
open LeanBoot.Fat (Volume File Read)
open LeanBoot.Spec.Fat (Geometry Walk Run Next Sound)

/-! ## The first sector -/

/-- What `lean_boot_fat_open` is asked. -/
structure Boot where
  /-- The first sector. -/
  sector : Nat → UInt8
  /-- How many sectors there are. -/
  blocks : UInt64
  /-- What the words held before. -/
  earlier : Nat → UInt64

/-- What the core must answer to it. -/
def Boot.answer (s : Sizes) (b : Boot) : Option Geometry :=
  Spec.Fat.opened b.blocks.toNat (bytes s.bytes.toNat b.sector)

/-- The words after that. -/
noncomputable def begun (s : Sizes) (b : Boot) : Mem s.words :=
  openCall s.bytes s.words b.blocks (input s.bytes b.sector) (s.mem b.earlier)

theorem begun_did (s : Sizes) (b : Boot) :
    accepted (begun s b) = b.answer s ∧ spent (begun s b) = 0 := by
  have h := open_did (input s.bytes b.sector) b.blocks (s.mem b.earlier)
  have e : begun s b = openVolume (input s.bytes b.sector) b.blocks (s.mem b.earlier) := by
    unfold begun openCall; rfl
  rw [input_view, ← e, spent_eq (begun s b), s.mem_rounds] at h
  unfold Boot.answer
  exact ⟨h.1, h.2⟩

/-- The linked call `lean_boot_fat_open` beside its specification. -/
noncomputable abbrev opener : LeanBoot.Core Sizes Boot (Option Geometry) where
  specification s b := b.answer s
  running s b := accepted (begun s b)
  rounds s b := spent (begun s b)
  budget _ := 0

theorem opener_kept : opener.Promise where
  equal s b := (begun_did s b).1
  bounded s b := Nat.le_of_eq (begun_did s b).2

/-! ## Files and directories -/

/-- A call after the volume was opened. -/
inductive Call where
  /-- Starts to read a file, by `lean_boot_fat_file`. -/
  | file (first size index cluster offset length : UInt64)
  /-- Starts to read a directory, by `lean_boot_fat_directory`. -/
  | directory (first : UInt64)
  /-- Goes on, by `lean_boot_fat_follow`, with this window of the table in memory. -/
  | follow (number size : UInt64) (table : Nat → UInt8)

/-- Where a reader is: what it was answered last, and the walk it is on. There is none before a
start and after a refusal. -/
structure Place where
  /-- The last answer. -/
  answer : Next
  /-- The walk. -/
  walk : Option Walk

/-- One call, by the specification. -/
def Call.next (g : Geometry) (p : Place) : Call → Place
  | .file first size index cluster offset length => ⟨.refused, some (g.file first.toNat size.toNat
      index.toNat cluster.toNat offset.toNat length.toNat)⟩
  | .directory first => ⟨.refused, some (Spec.Fat.directory first.toNat)⟩
  | .follow number size table => match p.walk with
    | none => ⟨.refused, none⟩
    | some k => match g.follow number.toNat (bytes size.toNat table) Spec.Fat.links k with
      | .run r go => ⟨.run r go, some go⟩
      | .table n f c go => ⟨.table n f c go, some go⟩
      | .finished at_ => ⟨.finished at_, some at_⟩
      | .refused => ⟨.refused, none⟩

/-- The words, and whether the caller may go on: it does not after a refusal. -/
structure State (w : UInt64) where
  /-- The words. -/
  mem : Mem w
  /-- Whether there is a walk. -/
  live : Bool
  /-- The last answer. -/
  answer : Next

open Classical in
/-- One call, by the running code. -/
noncomputable def Call.made {w : UInt64} (s : State w) : Call → State w
  | .file first size index cluster offset length =>
    ⟨fileCall w first size index cluster offset length s.mem, true, .refused⟩
  | .directory first => ⟨directoryCall w first s.mem, true, .refused⟩
  | .follow number size table =>
    if s.live then
      let m := followCall size w number (input size table) s.mem
      ⟨m, answer m ≠ .refused, answer m⟩
    else ⟨s.mem, false, .refused⟩

/-- What holds between the words and the specification. -/
structure Tells {w : UInt64} (blocks : Nat) (g : Geometry) (s : State w) (p : Place) : Prop where
  /-- The volume was accepted. -/
  sound : Sound blocks g
  /-- The words still say where everything is. -/
  geometry : geometry s.mem = g
  /-- The answers are the same. -/
  answer : s.answer = p.answer
  /-- And so is the walk. -/
  walk : p.walk = if s.live then some (walk s.mem) else none
  /-- Its numbers do not wrap round. -/
  steady : s.live = true → (Fat.walk s.mem).finished = false → Fat.Steady g (Fat.walk s.mem)

theorem mask_eq (x : UInt64) : (x &&& 0xffffffff).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]
  show x.toNat &&& (2 ^ 32 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem start_did (m : Mem w) (d cluster index from_ to finished : UInt64) :
    walk (start m d cluster index from_ to finished) =
      ⟨d = 1, cluster.toNat, index.toNat, cluster.toNat, from_.toNat, to.toNat, finished = 1⟩ ∧
    Same m (start m d cluster index from_ to finished) :=
  ⟨by simp [start, walk, move], by simp [start, geometry, move], by simp [start, move]⟩

theorem file_did {blocks : Nat} (m : Mem w) (s : Sound blocks (geometry m))
    (first size index cluster offset length : UInt64) :
    walk (file m first size index cluster offset length) = (geometry m).file first.toNat
      size.toNat index.toNat cluster.toNat offset.toNat length.toNat ∧
    Same m (file m first size index cluster offset length) ∧
    ((walk (file m first size index cluster offset length)).finished = false →
      Fat.Steady (geometry m) (walk (file m first size index cluster offset length))) := by
  obtain ⟨-, -, l3, l4, -⟩ := sound_sizes s
  have ef := mask_eq first
  have ec := mask_eq cluster
  have es := mask_eq size
  have bf : first.toNat % 2 ^ 32 < 4294967296 := Nat.mod_lt _ (by decide)
  have bc : cluster.toNat % 2 ^ 32 < 4294967296 := Nat.mod_lt _ (by decide)
  have bs : size.toNat % 2 ^ 32 < 4294967296 := Nat.mod_lt _ (by decide)
  have cs : (m.word 3 * m.word 2).toNat = (geometry m).cluster := by
    rw [UInt64.toNat_mul, Mem.word_eq, Mem.word_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt l4 (by decide))
  generalize hm : file m first size index cluster offset length = m'
  unfold file at hm
  unfold Geometry.file
  dsimp only at hm ⊢
  generalize first &&& 0xffffffff = f at ef hm
  generalize cluster &&& 0xffffffff = c at ec hm
  generalize size &&& 0xffffffff = z at es hm
  rw [← ef, ← ec, ← es]
  rw [← ef] at bf
  rw [← ec] at bc
  rw [← es] at bs
  have c1 : (z ≤ offset ∨ length = 0) ↔
      min (offset.toNat + length.toNat) z.toNat ≤ offset.toNat := by
    rw [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_zero]; omega
  by_cases a : z ≤ offset ∨ length = 0
  · rw [ite_eq_left a] at hm
    subst hm
    rw [ite_eq_left (c1.mp a)]
    obtain ⟨e, same⟩ := start_did m 0 f 0 0 0 1
    refine ⟨e, same, fun x => ?_⟩
    rw [e] at x; cases x
  · rw [ite_eq_right a] at hm
    rw [ite_eq_right (mt c1.mpr a)]
    have a' := mt c1.mpr a
    rw [not_or, UInt64.le_iff_toNat_le] at a
    have hz : (z - offset).toNat = z.toNat - offset.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have et : (if z - offset ≤ length then z else offset + length).toNat =
        min (offset.toNat + length.toNat) z.toNat := by
      rw [ite_toNat UInt64.le_iff_toNat_le, hz, UInt64.toNat_add]
      split
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    generalize (if z - offset ≤ length then z else offset + length) = to at et hm
    rw [← et] at a' ⊢
    have ht : to.toNat < 4294967296 := by omega
    have c2 : index ≤ offset / (m.word 3 * m.word 2) ↔
        index.toNat ≤ offset.toNat / (geometry m).cluster := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, cs]
    by_cases b : index ≤ offset / (m.word 3 * m.word 2)
    · rw [ite_eq_left b] at hm
      subst hm
      rw [ite_eq_left (c2.mp b)]
      obtain ⟨e, same⟩ := start_did m 0 c index offset to 0
      refine ⟨e, same, fun _ => ?_⟩
      rw [e]
      have mul : index.toNat * (geometry m).cluster ≤ offset.toNat :=
        (Nat.le_div_iff_mul_le (by omega)).mp (c2.mp b)
      exact ⟨bc, bc, .inl rfl, by dsimp only; omega, fun _ => ⟨Nat.not_le.mp a', ht⟩, nofun⟩
    · rw [ite_eq_right b] at hm
      subst hm
      rw [ite_eq_right (mt c2.mpr b)]
      obtain ⟨e, same⟩ := start_did m 0 f 0 offset to 0
      refine ⟨e, same, fun _ => ?_⟩
      rw [e]
      exact ⟨bf, bf, .inl rfl, by simp, fun _ => ⟨Nat.not_le.mp a', ht⟩, nofun⟩

theorem answer_cases (m : Mem w) : answer m = .refused ∨ (∃ r, answer m = .run r (walk m)) ∨
    (∃ n f c, answer m = .table n f c (walk m)) ∨ answer m = .finished (walk m) := by
  unfold answer
  by_cases a : m.read 0 = 0
  · rw [ite_eq_left a]; exact .inr (.inl ⟨_, rfl⟩)
  rw [ite_eq_right a]
  by_cases b : m.read 0 = 1
  · rw [ite_eq_left b]; exact .inr (.inr (.inl ⟨_, _, _, rfl⟩))
  rw [ite_eq_right b]
  by_cases c : m.read 0 = 2
  · rw [ite_eq_left c]; exact .inr (.inr (.inr rfl))
  · rw [ite_eq_right c]; exact .inl rfl

/-- The walk that an answer goes on with is the one in the words. -/
theorem answer_walk {m : Mem w} {p : Place} (h : p = match answer m with
      | .run r go => ⟨.run r go, some go⟩
      | .table n f c go => ⟨.table n f c go, some go⟩
      | .finished at_ => ⟨.finished at_, some at_⟩
      | .refused => ⟨.refused, none⟩) :
    p.answer = answer m ∧ p.walk = if answer m = .refused then none else some (walk m) := by
  rcases answer_cases m with e | ⟨_, e⟩ | ⟨_, _, _, e⟩ | e <;> rw [e] at h ⊢ <;> subst h <;> simp

theorem made_did {blocks : Nat} {g : Geometry} {s : State w} {p : Place} (h : Tells blocks g s p)
    (c : Call) : Tells blocks g (c.made s) (c.next g p) ∧
      spent (c.made s).mem ≤ spent s.mem + Spec.Fat.links := by
  obtain ⟨sound, geo, ans, wlk, steady⟩ := h
  subst geo
  cases c with
  | file first size index cluster offset length =>
    obtain ⟨e, same, st⟩ := file_did s.mem sound first size index cluster offset length
    exact ⟨⟨sound, same.geometry, rfl, (congrArg some e).symm, fun _ => st⟩,
      Nat.le_trans (Nat.le_of_eq same.rounds) (Nat.le_add_right _ _)⟩
  | directory first =>
    obtain ⟨e, same⟩ := start_did s.mem 1 (first &&& 0xffffffff) 0 0 0 0
    rw [mask_eq] at e
    refine ⟨⟨sound, same.geometry, rfl, (congrArg some e).symm, fun _ _ => ?_⟩,
      Nat.le_trans (Nat.le_of_eq same.rounds) (Nat.le_add_right _ _)⟩
    show Fat.Steady _ (walk (start s.mem 1 (first &&& 0xffffffff) 0 0 0 0))
    rw [e]
    have b : first.toNat % 2 ^ 32 < 4294967296 := Nat.mod_lt _ (by decide)
    exact ⟨b, b, .inl rfl, by simp, nofun, fun _ => Nat.zero_le _⟩
  | follow number size table =>
    unfold Call.made Call.next
    dsimp only
    rw [wlk]
    by_cases l : s.live = true
    · rw [ite_eq_left l, ite_eq_left l]
      have d := follow_did (input size table) number sound (steady l)
      rw [input_view] at d
      have e : followCall size w number (input size table) s.mem =
          follow (input size table) number s.mem := by unfold followCall; rfl
      rw [← e] at d
      generalize followCall size w number (input size table) s.mem = m at d
      obtain ⟨d1, d2, d3, d4⟩ := d
      dsimp only
      rw [← d1]
      obtain ⟨a1, a2⟩ := answer_walk (m := m) rfl
      refine ⟨⟨sound, d2, a1.symm, ?_, fun x y => ?_⟩, d4⟩
      · rw [a2]
        by_cases z : answer m = .refused
        · rw [ite_eq_left z]; simp [z]
        · rw [ite_eq_right z]; simp [z]
      · simp only [decide_eq_true_eq] at x
        exact d3 y x
    · rw [ite_eq_right l, ite_eq_right l]
      exact ⟨⟨sound, rfl, rfl, rfl, nofun⟩, Nat.le_add_right _ _⟩

/-- The words after the volume was opened and these calls were made. -/
noncomputable def played (s : Sizes) (b : Boot) (calls : List Call) : State s.words :=
  calls.foldl (fun s c => c.made s) ⟨begun s b, false, .refused⟩

/-- The same by the specification. -/
def plays (g : Geometry) (calls : List Call) : Place :=
  calls.foldl (fun p c => c.next g p) ⟨.refused, none⟩

theorem opened_geometry {m : Mem w} {g : Geometry} (h : accepted m = some g) : geometry m = g := by
  unfold accepted at h
  split at h
  · exact Option.some.inj h
  · cases h

theorem played_did {s : Sizes} {b : Boot} {g : Geometry} (h : b.answer s = some g)
    (calls : List Call) : Tells b.blocks.toNat g (played s b calls) (plays g calls) := by
  have start : Tells b.blocks.toNat g (w := s.words) ⟨begun s b, false, .refused⟩ ⟨.refused, none⟩ :=
    ⟨(Spec.Fat.opened_sound h).1, opened_geometry ((begun_did s b).1.trans h), rfl, rfl, nofun⟩
  unfold played plays
  revert start
  generalize (⟨begun s b, false, .refused⟩ : State s.words) = x
  generalize (⟨.refused, none⟩ : Place) = y
  induction calls generalizing x y with
  | nil => exact id
  | cons c calls ih => intro t; exact ih _ _ (made_did t c).1

/-- What the caller is answered by the last of some calls. -/
noncomputable def told (s : Sizes) (b : Boot) (calls : List Call) (last : Call) : Next :=
  if (accepted (begun s b)).isSome then (last.made (played s b calls)).answer else .refused

/-- What it must be answered. -/
def tells (s : Sizes) (b : Boot) (calls : List Call) (last : Call) : Next :=
  match b.answer s with
  | some g => (last.next g (plays g calls)).answer
  | none => .refused

/-- How many rounds the last call made. -/
noncomputable def cost (s : Sizes) (b : Boot) (calls : List Call) (last : Call) : Nat :=
  if (accepted (begun s b)).isSome then
    spent (last.made (played s b calls)).mem - spent (played s b calls).mem
  else 0

theorem told_did (s : Sizes) (b : Boot) (calls : List Call) (last : Call) :
    told s b calls last = tells s b calls last ∧ cost s b calls last ≤ Spec.Fat.links := by
  unfold told tells cost
  rw [(begun_did s b).1]
  cases h : b.answer s with
  | none => exact ⟨rfl, Nat.zero_le _⟩
  | some g =>
    obtain ⟨d, r⟩ := made_did (played_did h calls) last
    exact ⟨d.answer, by simp only [Option.isSome_some, ite_true]; omega⟩

/-- The linked calls `lean_boot_fat_file`, `lean_boot_fat_directory` and `lean_boot_fat_follow`
beside their specification. The input is the first sector, the calls that were made since the
volume was opened, and the one that is answered. After a refusal the caller goes on only with a
new start. -/
noncomputable abbrev follower : LeanBoot.Core Sizes (Boot × List Call × Call) Next where
  specification s i := tells s i.1 i.2.1 i.2.2
  running s i := told s i.1 i.2.1 i.2.2
  rounds s i := cost s i.1 i.2.1 i.2.2
  budget _ := Spec.Fat.links

theorem follower_kept : follower.Promise where
  equal s i := (told_did s i.1 i.2.1 i.2.2).1
  bounded s i := (told_did s i.1 i.2.1 i.2.2).2

end LeanBoot.Core.Fat
