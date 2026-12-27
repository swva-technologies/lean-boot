-- SPDX-License-Identifier: MIT
import LeanBoot.Fat.Refinement

/-!
# FAT volumes: what the specification reads

The runs that `LeanBoot.Spec.Fat.Geometry.follow` answers, one after the other, are the bytes
that the chain names, and every sector it asks for is inside the volume.
-/

namespace LeanBoot.Spec.Fat

open LeanBoot.Fat (Volume Read)
open LeanBoot.Core.Fat (sector_le)

/-! ## Numbers -/

/-- Where a run is, and that it is inside the volume. -/
theorem run_place {blocks : Nat} {g : Geometry} (s : Sound blocks g) {k : Walk} {to n : Nat}
    (h2 : 2 ≤ k.first) (hn : k.first + n ≤ g.clusters + 2) (lt : k.from_ < to)
    (le : to ≤ (k.from_ / g.cluster + n) * g.cluster) :
    let r := g.run k to
    r.sector * g.sector + r.skip =
        g.dataStart * g.sector + (k.first - 2) * g.cluster + k.from_ % g.cluster ∧
      r.sector + r.count ≤ blocks ∧
      ∀ i < r.bytes, (r.sector * g.sector + r.skip + i) / g.sector < r.sector + r.count ∧
        r.sector ≤ (r.sector * g.sector + r.skip + i) / g.sector := by
  have l := sector_le s.sector
  have e := s.each
  have cpos : 0 < g.cluster := Nat.mul_pos e.1 (by omega)
  have hd := s.data
  unfold Geometry.run
  dsimp only
  have o1 : k.from_ % g.cluster % g.sector = k.from_ % g.sector := by
    unfold Geometry.cluster; exact Nat.mod_mul_left_mod _ _ _
  have o2 := Nat.div_add_mod (k.from_ % g.cluster) g.sector
  have o3 := Nat.div_add_mod k.from_ g.cluster
  have o4 := Nat.mod_lt k.from_ cpos
  have m1 : (k.first - 2) * g.cluster = (k.first - 2) * g.each * g.sector := by
    unfold Geometry.cluster; rw [Nat.mul_assoc]
  have m2 : (g.dataStart + (k.first - 2) * g.each + k.from_ % g.cluster / g.sector) * g.sector =
      g.dataStart * g.sector + (k.first - 2) * g.cluster +
        g.sector * (k.from_ % g.cluster / g.sector) := by
    rw [m1, Nat.add_mul, Nat.add_mul, Nat.mul_comm g.sector]
  have m3 : (g.dataStart + (k.first - 2) * g.each + k.from_ % g.cluster / g.sector) * g.sector +
      k.from_ % g.sector =
      g.dataStart * g.sector + (k.first - 2) * g.cluster + k.from_ % g.cluster := by
    rw [m2]; omega
  refine ⟨m3, ?_, fun i hi => ?_⟩
  · have m4 : (k.from_ / g.cluster + n) * g.cluster =
        g.cluster * (k.from_ / g.cluster) + n * g.cluster := by
      rw [Nat.add_mul, Nat.mul_comm g.cluster]
    have m5 : (k.first - 2 + n) * g.cluster = (k.first - 2) * g.cluster + n * g.cluster :=
      Nat.add_mul _ _ _
    have m6 : (k.first - 2 + n) * g.cluster ≤ g.clusters * g.cluster :=
      Nat.mul_le_mul_right _ (by omega)
    have m7 : (g.dataStart + g.clusters * g.each) * g.sector =
        g.dataStart * g.sector + g.clusters * g.cluster := by
      unfold Geometry.cluster; rw [Nat.add_mul, Nat.mul_assoc]
    have m8 := Nat.div_mul_le_self (k.from_ % g.sector + (to - k.from_) + g.sector - 1) g.sector
    generalize (k.from_ % g.sector + (to - k.from_) + g.sector - 1) / g.sector = count at m8
    generalize g.dataStart + (k.first - 2) * g.each + k.from_ % g.cluster / g.sector = sector at m3
    have m9 : (sector + count) * g.sector < (g.dataStart + g.clusters * g.each + 1) * g.sector := by
      rw [Nat.add_mul, Nat.succ_mul, m7]; omega
    have := Nat.lt_of_mul_lt_mul_right m9
    omega
  · generalize g.dataStart + (k.first - 2) * g.each + k.from_ % g.cluster / g.sector = sector
    have d : (sector * g.sector + k.from_ % g.sector + i) / g.sector =
        sector + (k.from_ % g.sector + i) / g.sector := by
      rw [Nat.add_assoc, Nat.add_comm (sector * g.sector), Nat.add_mul_div_right _ _ (by omega),
        Nat.add_comm]
    rw [d]
    refine ⟨Nat.add_lt_add_left ?_ _, Nat.le_add_right _ _⟩
    refine (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_
    have := Nat.lt_div_mul_add (a := k.from_ % g.sector + (to - k.from_) + g.sector - 1)
      (b := g.sector) (by omega)
    omega

/-- A byte of a run is the byte of the cluster that holds it. -/
theorem run_byte {g : Geometry} {blocks : Nat} {byte : Nat → UInt8} {first from_ i : Nat}
    (h2 : 2 ≤ first) :
    (g.volume blocks byte).place (first + ((from_ + i) / g.cluster - from_ / g.cluster))
        ((from_ + i) % g.cluster) =
      g.dataStart * g.sector + (first - 2) * g.cluster + from_ % g.cluster + i := by
  unfold Volume.place Geometry.volume
  dsimp only
  have o1 := Nat.div_add_mod (from_ + i) g.cluster
  have o2 := Nat.div_add_mod from_ g.cluster
  have le : from_ / g.cluster ≤ (from_ + i) / g.cluster := Nat.div_le_div_right (by omega)
  generalize (from_ + i) / g.cluster = q at *
  generalize from_ / g.cluster = p at *
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  have m : (first + (p + d - p) - 2) * g.cluster = (first - 2) * g.cluster + g.cluster * d := by
    rw [show first + (p + d - p) - 2 = first - 2 + d by omega, Nat.add_mul, Nat.mul_comm d]
  have m2 : g.cluster * (p + d) = g.cluster * p + g.cluster * d := Nat.mul_add _ _ _
  rw [m]; omega

/-! ## Paths in the table -/

/-- From cluster `a`, the clusters `l` one after the other, and then `c`. -/
inductive Path (v : Volume) (a : Nat) : List Nat → Nat → Prop where
  /-- Nothing was followed yet. -/
  | none : Path v a [] a
  /-- One more link. -/
  | link {l : List Nat} {c : Nat} : Path v a l c → v.IsData c → Path v a (l ++ [c]) (v.table c)

theorem chain_append {v : Volume} {c d : Nat} (hd : v.IsData d) : ∀ {l : List Nat} {a : Nat},
    v.Chain a (l ++ [c]) → v.table c = d → v.Chain a (l ++ [c] ++ [d])
  | [], _, h, e => by
    cases h with
    | one x => exact .next x (by rw [e]; exact .one hd)
    | next x y => cases y
  | b :: l, a, h, e => by
    cases l with
    | nil =>
      cases h with
      | next x y => exact .next x (chain_append (l := []) hd y e)
    | cons b' l =>
      cases h with
      | next x y => exact .next x (chain_append (l := b' :: l) hd y e)

/-- A path that ends in a data cluster is a chain. -/
theorem Path.chain {v : Volume} {a c : Nat} {l : List Nat} (h : Path v a l c)
    (hc : v.IsData c) : v.Chain a (l ++ [c]) := by
  induction h with
  | none => exact .one hc
  | link p hd ih => exact chain_append hc (ih hd) rfl

/-! ## What was read so far -/

/-- Adds a run to what was read. -/
def add (v : Volume) (r : Read) (x : Run) : Read :=
  { r with
    bytes := r.bytes ++ (List.range x.bytes).map fun i => v.byte (x.sector * v.sectorSize + x.skip + i)
    sectors := r.sectors ++ (List.range x.count).map (x.sector + ·) }

/-- Adds sectors of the table to what was asked for. -/
def look (r : Read) (first count : Nat) : Read :=
  { r with sectors := r.sectors ++ (List.range count).map (first + ·) }

/-- The bytes that were read are those from `offset` on that these clusters hold, and the
sectors are inside the volume. -/
structure Right (v : Volume) (offset : Nat) (chain : List Nat) (r : Read) : Prop where
  /-- Each byte is that of its cluster. -/
  bytes : ∀ i < r.bytes.length, ∃ c, chain[(offset + i) / v.clusterSize]? = some c ∧
    r.Has v i (v.place c ((offset + i) % v.clusterSize))
  /-- No sector is outside. -/
  sectors : ∀ n ∈ r.sectors, n < v.sectors

theorem Right.more {v : Volume} {offset : Nat} {chain : List Nat} {r : Read}
    (h : Right v offset chain r) (rest : List Nat) : Right v offset (chain ++ rest) r where
  bytes i hi := by
    obtain ⟨c, e, x⟩ := h.bytes i hi
    refine ⟨c, ?_, x⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e
  sectors := h.sectors

theorem Right.look {v : Volume} {offset : Nat} {chain : List Nat} {r : Read}
    (h : Right v offset chain r) {first count : Nat} (le : first + count ≤ v.sectors) :
    Right v offset chain (look r first count) where
  bytes i hi := by
    obtain ⟨c, e, x⟩ := h.bytes i hi
    exact ⟨c, e, x.1, fun p => List.mem_append_left _ (x.2 p)⟩
  sectors n hn := by
    rcases List.mem_append.mp hn with hn | hn
    · exact h.sectors n hn
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
      have := List.mem_range.mp hi
      omega

/-- A walk that is not finished, and what was read on it. -/
structure Going (g : Geometry) (v : Volume) (start offset : Nat) (k : Walk) (l : List Nat)
    (r : Read) : Prop where
  /-- The clusters before this one. -/
  path : Path v start l k.cluster
  /-- There are as many as the walk counted. -/
  index : l.length = k.index
  /-- The run starts among them, or here. -/
  first : k.first ≤ k.cluster ∧ k.cluster - k.first ≤ k.index
  /-- Its clusters lie one after the other. -/
  run : ∀ j < k.cluster - k.first, l[k.index - (k.cluster - k.first) + j]? = some (k.first + j)
  /-- What is still to be read starts in its first cluster, or later if it has only one. -/
  begins : k.index - (k.cluster - k.first) = k.from_ / g.cluster ∨
    k.first = k.cluster ∧ k.index ≤ k.from_ / g.cluster
  /-- What was read ends there. -/
  length : offset + r.bytes.length = k.from_
  /-- And it is right. -/
  right : Right v offset l r
  /-- There is something left to read of a file, here or later. -/
  file : k.directory = false → k.from_ < k.to ∧ k.index * g.cluster < k.to
  /-- A directory is read cluster by cluster. -/
  tree : k.directory = true → k.from_ = (k.index - (k.cluster - k.first)) * g.cluster

/-- A walk that is finished, and what was read on it. -/
structure Done (g : Geometry) (v : Volume) (start offset to : Nat) (k : Walk) (l : List Nat)
    (r : Read) : Prop where
  /-- The clusters before the last. -/
  path : Path v start l k.cluster
  /-- There are as many as the walk counted. -/
  index : l.length = k.index
  /-- The last one. -/
  data : v.IsData k.cluster
  /-- What was read is right. -/
  right : Right v offset (l ++ [k.cluster]) r
  /-- A file was read as far as it was asked for. -/
  file : k.directory = false → offset + r.bytes.length = to ∧ k.index * g.cluster ≤ to
  /-- A directory was read whole. -/
  tree : k.directory = true → v.isEnd (v.table k.cluster) = true ∧
    offset + r.bytes.length = (k.index + 1) * g.cluster ∧
    (k.index + 1) * g.cluster ≤ directoryMost

/-! ## One step -/

/-- Adding the run up to a byte of the cluster that is looked at. -/
theorem add_right {blocks : Nat} {g : Geometry} {byte : Nat → UInt8} (s : Sound blocks g)
    {start offset : Nat} {k : Walk} {l : List Nat} {r : Read}
    (h : Going g (g.volume blocks byte) start offset k l r) (h2 : 2 ≤ k.first)
    (hc : k.cluster < g.clusters + 2) {to : Nat} (lt : k.from_ < to)
    (le : to ≤ (k.index + 1) * g.cluster) :
    Right (g.volume blocks byte) offset (l ++ [k.cluster]) (add (g.volume blocks byte) r (g.run k to)) ∧
      offset + (add (g.volume blocks byte) r (g.run k to)).bytes.length = to := by
  have l0 := sector_le s.sector
  have cpos : 0 < g.cluster := Nat.mul_pos s.each.1 (by omega)
  obtain ⟨f1, f2⟩ := h.first
  have f3 := h.index
  -- The run starts in its first cluster: otherwise nothing of this cluster would be left.
  have b : k.index - (k.cluster - k.first) = k.from_ / g.cluster := by
    rcases h.begins with b | ⟨b1, b2⟩
    · exact b
    · have : k.from_ / g.cluster < k.index + 1 :=
        (Nat.div_lt_iff_lt_mul cpos).mpr (Nat.lt_of_lt_of_le lt le)
      omega
  have p := run_place s (k := k) (to := to) (n := k.cluster - k.first + 1) h2 (by omega) lt
    (by rw [← b, show k.index - (k.cluster - k.first) + (k.cluster - k.first + 1) = k.index + 1 by
      omega]; exact le)
  dsimp only at p
  obtain ⟨p1, p2, p3⟩ := p
  have rb : (g.run k to).bytes = to - k.from_ := rfl
  have len := h.length
  have total : offset + (add (g.volume blocks byte) r (g.run k to)).bytes.length = to := by
    simp only [add, List.length_append, List.length_map, List.length_range, rb]
    omega
  refine ⟨⟨fun i hi => ?_, fun n hn => ?_⟩, total⟩
  · simp only [add, List.length_append, List.length_map, List.length_range, rb] at hi
    by_cases old : i < r.bytes.length
    · obtain ⟨c, e, x, y⟩ := (h.right.more [k.cluster]).bytes i old
      refine ⟨c, e, ?_, fun p => List.mem_append_left _ (y p)⟩
      simp only [add]
      rw [List.getElem?_append_left old]; exact x
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp old)
      have hj : j < to - k.from_ := by omega
      have eo : offset + (r.bytes.length + j) = k.from_ + j := by omega
      have q1 : k.from_ / g.cluster ≤ (k.from_ + j) / g.cluster :=
        Nat.div_le_div_right (by omega)
      have q2 : (k.from_ + j) / g.cluster < k.index + 1 :=
        (Nat.div_lt_iff_lt_mul cpos).mpr (Nat.lt_of_lt_of_le (by omega) le)
      refine ⟨k.first + ((k.from_ + j) / g.cluster - k.from_ / g.cluster), ?_, ?_⟩
      · rw [eo]
        show (l ++ [k.cluster])[(k.from_ + j) / g.cluster]? = _
        generalize (k.from_ + j) / g.cluster = q at q1 q2
        by_cases last : q = k.index
        · rw [last, ← f3, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          simp only [List.getElem?_cons_zero, Option.some.injEq]
          omega
        · rw [List.getElem?_append_left (by omega)]
          have x := h.run (q - k.from_ / g.cluster) (by omega)
          rw [b, show k.from_ / g.cluster + (q - k.from_ / g.cluster) = q by omega] at x
          exact x
      · rw [eo]
        have e : (g.volume blocks byte).place
            (k.first + ((k.from_ + j) / g.cluster - k.from_ / g.cluster))
            ((k.from_ + j) % (g.volume blocks byte).clusterSize) =
            (g.run k to).sector * g.sector + (g.run k to).skip + j := by
          rw [p1]; exact run_byte h2
        rw [e]
        obtain ⟨p4, p5⟩ := p3 j hj
        refine ⟨?_, fun _ => ?_⟩
        · simp only [add]
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
            List.getElem?_map, List.getElem?_range (show j < (g.run k to).bytes from hj)]
          rfl
        · refine List.mem_append_right _ (List.mem_map.mpr
            ⟨((g.run k to).sector * g.sector + (g.run k to).skip + j) / g.sector -
              (g.run k to).sector, List.mem_range.mpr (by omega), ?_⟩)
          show (g.run k to).sector + _ = _ / g.sector
          omega
  · rcases List.mem_append.mp hn with hn | hn
    · exact h.right.sectors n hn
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
      have := List.mem_range.mp hi
      show _ < blocks
      omega

/-! ## The table through a window -/

theorem little_same {a b : Bytes} : ∀ (k : Nat) {p q : Nat},
    (∀ j < k, a.byte (p + j) = b.byte (q + j)) → a.little p k = b.little q k
  | 0, _, _, _ => rfl
  | k + 1, p, q, h => by
    have h0 := h 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at h0
    have t := little_same (a := a) (b := b) k (p := p + 1) (q := q + 1) fun j hj => by
      rw [show p + 1 + j = p + (j + 1) by omega, show q + 1 + j = q + (j + 1) by omega]
      exact h (j + 1) (by omega)
    rw [Bytes.little, Bytes.little, h0, t]

/-- The first sector of a part of the table. -/
def Geometry.windowFirst (g : Geometry) (number : Nat) : Nat :=
  g.tableStart + number * (window / g.sector)

/-- How many sectors it has. -/
def Geometry.windowCount (g : Geometry) (number : Nat) : Nat :=
  min (window / g.sector) (g.tableSectors - number * (window / g.sector))

/-- Its bytes, as they are read. -/
def Geometry.part (g : Geometry) (byte : Nat → UInt8) (number : Nat) : Bytes :=
  ⟨g.windowCount number * g.sector, fun i => if i < g.windowCount number * g.sector then
    byte (g.windowFirst number * g.sector + i) else 0⟩

/-- An entry has the same value in its part of the table as in the volume. -/
theorem part_entry {blocks : Nat} {g : Geometry} (s : Sound blocks g) (byte : Nat → UInt8)
    {c : Nat} (hc : c < g.clusters + 2) :
    g.entry c (g.part byte (g.at_ c / window)) (g.at_ c % window) =
      (g.volume blocks byte).table c := by
  have l := sector_le s.sector
  have one : window / g.sector * g.sector = window := by
    have h := s.sector
    simp only [sectorSizes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> rw [h] <;> rfl
  have cov := s.covers
  have m : (c + 1) * g.bits ≤ (g.clusters + 2) * g.bits := Nat.mul_le_mul_right _ hc
  have dm := Nat.div_add_mod (g.at_ c) window
  -- As many bytes as are read at a place are in the window, if they are in the table.
  have key : ∀ size, g.at_ c + size ≤ g.tableSectors * g.sector →
      g.at_ c % window + size ≤ window → ∀ j < size,
      (g.part byte (g.at_ c / window)).byte (g.at_ c % window + j) =
        byte (g.tableStart * g.sector + g.at_ c + j) := by
    intro size h1 h2 j hj
    unfold Geometry.part Geometry.windowCount Geometry.windowFirst
    dsimp only
    generalize g.at_ c / window = number at dm
    have e1 : number * (window / g.sector) * g.sector = window * number := by
      rw [Nat.mul_assoc, one, Nat.mul_comm]
    have e2 : min (window / g.sector) (g.tableSectors - number * (window / g.sector)) * g.sector =
        min window (g.tableSectors * g.sector - window * number) := by
      rw [← Nat.mul_min_mul_right, one, Nat.sub_mul, e1]
    rw [e2, ite_eq_left (by omega), Nat.add_mul, e1]
    congr 1; omega
  unfold Geometry.volume Geometry.entry
  dsimp only
  rcases s.bits with b | b | b
  · have few := s.few b
    have a : g.at_ c = c * 12 / 8 := by unfold Geometry.at_; rw [b]
    have n32 : g.bits ≠ 32 := by omega
    have n16 : g.bits ≠ 16 := by omega
    rw [b] at cov m
    have fits : g.at_ c % window + 2 ≤ window := by
      show g.at_ c % 8192 + 2 ≤ 8192; omega
    rw [ite_eq_right n32, ite_eq_right n16, ite_eq_right n32, ite_eq_right n16,
      little_same (a := g.part byte (g.at_ c / window)) (b := ⟨0, byte⟩) 2 (key 2 (by omega) fits)]
  · have a : g.at_ c = c * 16 / 8 := by unfold Geometry.at_; rw [b]
    have n32 : g.bits ≠ 32 := by omega
    rw [b] at cov m
    have fits : g.at_ c % window + 2 ≤ window := by
      show g.at_ c % 8192 + 2 ≤ 8192; omega
    rw [ite_eq_right n32, ite_eq_left b, ite_eq_right n32, ite_eq_left b,
      little_same (a := g.part byte (g.at_ c / window)) (b := ⟨0, byte⟩) 2 (key 2 (by omega) fits)]
  · have a : g.at_ c = c * 32 / 8 := by unfold Geometry.at_; rw [b]
    rw [b] at cov m
    have fits : g.at_ c % window + 4 ≤ window := by
      show g.at_ c % 8192 + 4 ≤ 8192; omega
    rw [ite_eq_left b, ite_eq_left b,
      little_same (a := g.part byte (g.at_ c / window)) (b := ⟨0, byte⟩) 4 (key 4 (by omega) fits)]

/-- A window that some entry is in starts inside the table. -/
theorem part_inside {blocks : Nat} {g : Geometry} (s : Sound blocks g) {c : Nat}
    (hc : c < g.clusters + 2) : g.windowFirst (g.at_ c / window) + g.windowCount (g.at_ c / window) ≤
      blocks := by
  have l := sector_le s.sector
  have one : window / g.sector * g.sector = window := by
    have h := s.sector
    simp only [sectorSizes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> rw [h] <;> rfl
  have table := s.table
  have root := s.root
  have data := s.data
  have inside : g.at_ c < g.tableSectors * g.sector := by
    unfold Geometry.at_
    refine Nat.div_lt_of_lt_mul ?_
    rw [Nat.mul_comm 8]
    exact Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hc (by rcases s.bits with b | b | b <;> omega)) s.covers
  have lt : g.at_ c / window * (window / g.sector) < g.tableSectors := by
    refine Nat.lt_of_mul_lt_mul_right (a := g.sector) ?_
    rw [Nat.mul_assoc, one]
    exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) inside
  unfold Geometry.windowFirst Geometry.windowCount
  omega

/-! ## Following -/

theorem Path.data {v : Volume} {a c : Nat} {l : List Nat} (h : Path v a l c) :
    ∀ x ∈ l, v.IsData x := by
  induction h with
  | none => intro x hx; cases hx
  | link _ hd ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · rw [List.mem_singleton.mp hx]; exact hd

/-- What an answer is, after `r` was read. -/
def Right.Next (g : Geometry) (blocks : Nat) (byte : Nat → UInt8) (start offset : Nat) (k : Walk)
    (r : Read) : Next → Prop
  | .run x go => go.directory = k.directory ∧ go.to = k.to ∧ ∃ l,
      (go.finished = false ∧ Going g (g.volume blocks byte) start offset go l
        (add (g.volume blocks byte) r x)) ∨
      (go.finished = true ∧ Done g (g.volume blocks byte) start offset k.to go l
        (add (g.volume blocks byte) r x))
  | .table number first count go => first = g.windowFirst number ∧ count = g.windowCount number ∧
      number < 2 ^ 32 ∧ first + count ≤ blocks ∧ go.directory = k.directory ∧ go.to = k.to ∧
      go.finished = false ∧ ∃ l, Going g (g.volume blocks byte) start offset go l r
  | .finished _ => False
  | .refused => True

theorem follow_right {blocks : Nat} {g : Geometry} {byte : Nat → UInt8} (s : Sound blocks g)
    {number : Nat} {table : Bytes}
    (ht : table = g.part byte number ∨ ∀ c < g.clusters + 2, g.at_ c / window ≠ number)
    {start offset : Nat} : ∀ {most : Nat} {k : Walk} {l : List Nat} {r : Read},
      k.finished = false → Going g (g.volume blocks byte) start offset k l r →
      Right.Next g blocks byte start offset k r (g.follow number table most k) := by
  have l0 := sector_le s.sector
  have cpos : 0 < g.cluster := Nat.mul_pos s.each.1 (by omega)
  intro most
  induction most with
  | zero => intro k l r _ _; exact trivial
  | succ most ih =>
    intro k l r hf h
    rw [Geometry.follow]
    dsimp only
    rw [ite_eq_right (by rw [hf]; decide)]
    by_cases c1 : k.cluster < 2 ∨ g.clusters + 2 ≤ k.cluster
    · rw [ite_eq_left c1]; exact trivial
    rw [ite_eq_right c1]
    rw [not_or, Nat.not_lt, Nat.not_le] at c1
    have data : (g.volume blocks byte).IsData k.cluster := c1
    obtain ⟨f1, f2⟩ := h.first
    have hi := h.index
    have h2 : 2 ≤ k.first := by
      by_cases e : k.first = k.cluster
      · rw [e]; exact c1.1
      · have x := h.run 0 (by omega)
        exact (h.path.data _ (List.mem_of_getElem? x)).1
    have sm : (k.index + 1) * g.cluster = k.index * g.cluster + g.cluster := Nat.succ_mul _ _
    generalize hstop : (k.index + 1) * g.cluster = stop at sm
    by_cases c2 : k.directory = true ∧ directoryMost < stop
    · rw [ite_eq_left c2]; exact trivial
    rw [ite_eq_right c2]
    -- A directory is read from before this cluster on.
    have low : k.directory = true → k.from_ < stop := fun d => by
      have t := h.tree d
      have : (k.index - (k.cluster - k.first)) * g.cluster ≤ k.index * g.cluster :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
    by_cases c3 : ¬ k.directory = true ∧ k.to ≤ stop
    · rw [ite_eq_left c3]
      have dir := Bool.eq_false_iff.mpr c3.1
      have fl := h.file dir
      have a := add_right s h h2 c1.2 fl.1 (by rw [hstop]; exact c3.2)
      exact ⟨rfl, rfl, l, .inr ⟨rfl, ⟨h.path, hi, data, a.1, fun _ => ⟨a.2, Nat.le_of_lt fl.2⟩,
        fun d => absurd d c3.1⟩⟩⟩
    rw [ite_eq_right c3]
    have more : k.directory = false → stop < k.to := fun d =>
      Nat.not_le.mp fun x => c3 ⟨by rw [d]; decide, x⟩
    by_cases c4 : g.at_ k.cluster / window ≠ number
    · rw [ite_eq_left c4]
      have small : g.at_ k.cluster / window < 2 ^ 32 := by
        have := s.clusters
        have : k.cluster * g.bits ≤ 0xffffff7 * 32 :=
          Nat.mul_le_mul (by omega) (by rcases s.bits with b | b | b <;> omega)
        unfold Geometry.at_
        refine Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ?_
        omega
      exact ⟨rfl, rfl, small, part_inside s c1.2, rfl, rfl, hf, l, h⟩
    rw [ite_eq_right c4]
    have c4 := Decidable.not_not.mp c4
    have et : g.entry k.cluster table (g.at_ k.cluster % window) =
        (g.volume blocks byte).table k.cluster := by
      rcases ht with ht | ht
      · rw [ht, ← c4]; exact part_entry s byte c1.2
      · exact absurd c4 (ht _ c1.2)
    rw [et]
    have link := h.path.link data
    generalize hn : (g.volume blocks byte).table k.cluster = next at link et
    have hi' : (l ++ [k.cluster]).length = k.index + 1 := by simp [hi]
    by_cases c5 : k.directory = true ∧ g.isEnd next = true
    · rw [ite_eq_left c5]
      have a := add_right s h h2 c1.2 (low c5.1) (Nat.le_of_eq hstop.symm)
      refine ⟨rfl, rfl, l, .inr ⟨rfl, ⟨h.path, hi, data, a.1, fun d => ?_, fun _ => ?_⟩⟩⟩
      · exact absurd (d.symm.trans c5.1) (by decide)
      · refine ⟨?_, by dsimp only; rw [hstop]; exact a.2, by
          dsimp only; rw [hstop]; exact Nat.not_lt.mp fun x => c2 ⟨c5.1, x⟩⟩
        show g.isEnd ((g.volume blocks byte).table k.cluster) = true
        rw [hn]; exact c5.2
    rw [ite_eq_right c5]
    by_cases c6 : stop ≤ k.from_
    · rw [ite_eq_left c6]
      refine ih hf ⟨link, hi', ⟨Nat.le_refl _, by simp⟩, fun j hj => ?_, .inr ⟨rfl, ?_⟩, h.length,
        h.right.more _, fun d => ⟨(h.file d).1, ?_⟩, fun d => ?_⟩
      · dsimp only at hj; omega
      · exact (Nat.le_div_iff_mul_le cpos).mpr (by rw [hstop]; exact c6)
      · dsimp only; rw [hstop]; exact more d
      · have := low d; omega
    rw [ite_eq_right c6]
    have inside : k.from_ / g.cluster < k.index + 1 :=
      (Nat.div_lt_iff_lt_mul cpos).mpr (by rw [hstop]; omega)
    have begins : k.index - (k.cluster - k.first) = k.from_ / g.cluster := by
      rcases h.begins with b | ⟨b1, b2⟩ <;> omega
    by_cases c7 : next = k.cluster + 1
    · rw [ite_eq_left c7]
      subst c7
      have d1 : k.cluster + 1 - k.first = k.cluster - k.first + 1 := by omega
      have d2 : k.index + 1 - (k.cluster - k.first + 1) = k.index - (k.cluster - k.first) := by omega
      refine ih hf ⟨link, hi', ⟨?_, ?_⟩, fun j hj => ?_, .inl ?_, h.length,
        h.right.more _, fun d => ⟨(h.file d).1, ?_⟩, fun d => ?_⟩ <;> dsimp only
      · omega
      · omega
      · dsimp only at hj
        rw [d1] at hj ⊢
        rw [d2]
        by_cases last : j = k.cluster - k.first
        · subst last
          rw [show k.index - (k.cluster - k.first) + (k.cluster - k.first) = l.length by omega,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          simp only [List.getElem?_cons_zero, Option.some.injEq]
          omega
        · rw [List.getElem?_append_left (by omega)]
          exact h.run j (by omega)
      · rw [d1, d2]; exact begins
      · rw [hstop]; exact more d
      · rw [d1, d2]; exact h.tree d
    rw [ite_eq_right c7]
    have a := add_right s h h2 c1.2 (Nat.not_le.mp c6) (Nat.le_of_eq hstop.symm)
    refine ⟨rfl, rfl, l ++ [k.cluster], .inl ⟨hf, ⟨link, hi', ⟨Nat.le_refl _, by simp⟩,
      fun j hj => ?_, .inl ?_, a.2, a.1, fun d => ⟨more d, ?_⟩, fun _ => ?_⟩⟩⟩ <;> dsimp only
    · dsimp only at hj; omega
    · rw [Nat.sub_self, Nat.sub_zero, ← hstop, Nat.mul_div_cancel _ cpos]
    · rw [hstop]; exact more d
    · rw [Nat.sub_self, Nat.sub_zero, hstop]

end LeanBoot.Spec.Fat

/-!
# FAT volumes: the core keeps its promises

`reading`, `directory` and `root` are what the firmware reads with the linked calls. It asks what
to read next, reads that, and asks again, until the core says that this was all. The proof is
about any volume whose first sector the core accepted, whatever its allocation table holds.
-/

namespace LeanBoot.Core.Fat

open LeanBoot.Core.DeviceTree (bytes)
open LeanBoot.Fat (Volume File Read)
open LeanBoot.Spec.Fat (Geometry Walk Run Next Sound Going Done Right window)

/-- The words a caller hands over, and what they hold before the first call. -/
structure Room where
  /-- How many words. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat
  /-- What they held. -/
  earlier : Nat → UInt64
  /-- The calls that were made before, for other files. -/
  before : List Call

/-- The words of the firmware, for the first file that it reads. -/
def Room.firmware : Room := ⟨32, by decide, fun _ => 0, []⟩

/-- What is handed over with the first sector. -/
def Room.sizes (r : Room) (v : Volume) : Sizes := ⟨UInt64.ofNat v.sectorSize, r.words, r.enough⟩

/-- The first sector. -/
def Room.boot (r : Room) (v : Volume) : Boot := ⟨v.byte, UInt64.ofNat v.sectors, r.earlier⟩

open Classical in
/-- Where everything is, by the running code, if this is what the first sector of the volume
says. -/
noncomputable def shown (r : Room) (v : Volume) : Option Geometry :=
  if v.sectors < 2 ^ 64 ∧ v.sectorSize < 2 ^ 64 then
    match opener.running (r.sizes v) (r.boot v) with
    | some g => if v = g.volume v.sectors v.byte then some g else none
    | none => none
  else none

/-- The call that goes on with a part of the table that was read. -/
def held (v : Volume) (number first count : Nat) : Call :=
  .follow (UInt64.ofNat number) (UInt64.ofNat (count * v.sectorSize))
    fun i => v.byte (first * v.sectorSize + i)

/-- The call before any part was read. No entry is in the last window there could be. -/
def bare : Call := .follow 0xffffffffffffffff 0 fun _ => 0

/-- How often the firmware asks what to read, at most. There is an answer for each cluster and
one for each part of the table. -/
def asks : Nat := 2 ^ 25

/-- Asks what to read and reads it, until everything is read. The firmware keeps parts of the
table that it read before, and does not read them again. -/
noncomputable def drive (r : Room) (v : Volume) : (most : Nat) → List Call → Call → Read →
    Option (Walk × Read)
  | 0, _, _, _ => none
  | most + 1, calls, call, sofar =>
    match follower.running (r.sizes v) (r.boot v, calls, call) with
    | .run x _ => drive r v most (calls ++ [call]) call (Spec.Fat.add v sofar x)
    | .table number first count _ =>
      drive r v most (calls ++ [call]) (held v number first count) (Spec.Fat.look sofar first count)
    | .finished k => some (k, sofar)
    | .refused => none

/-- Nothing was read. -/
def nothing : Read := ⟨[], [], 0⟩

/-- Goes on in a file from a place in its chain that was reached before: `cluster`, after `index`
others. The place that this read reaches is told beside what was read. -/
noncomputable def resuming (r : Room) (v : Volume) (f : File) (index cluster offset length : Nat) :
    Option (Walk × Read) :=
  if (shown r v).isSome ∧ f.first < 2 ^ 32 ∧ f.size < 2 ^ 32 ∧ index < 2 ^ 32 ∧ cluster < 2 ^ 32 ∧
      offset < 2 ^ 64 ∧ length < 2 ^ 64 then
    drive r v asks (r.before ++ [.file (UInt64.ofNat f.first) (UInt64.ofNat f.size)
      (UInt64.ofNat index) (UInt64.ofNat cluster) (UInt64.ofNat offset) (UInt64.ofNat length)])
      bare nothing
  else none

/-- Reads a part of a file from the start of its chain. -/
noncomputable def reading (r : Room) (v : Volume) (f : File) (offset length : Nat) : Option Read :=
  (resuming r v f 0 f.first offset length).map fun a => { a.2 with links := a.1.index }

/-- Reads a directory. The last link is the one that leads to the end mark. -/
noncomputable def directory (r : Room) (v : Volume) (first : Nat) : Option Read :=
  if (shown r v).isSome ∧ first < 2 ^ 32 then
    (drive r v asks (r.before ++ [.directory (UInt64.ofNat first)]) bare nothing).map fun a =>
      { a.2 with links := a.1.index + 1 }
  else none

/-- Reads the fixed root directory, in one piece. -/
noncomputable def root (r : Room) (v : Volume) : Option Read :=
  match shown r v with
  | some g => if g.rootSectors = 0 then none else
      some (Spec.Fat.add v nothing ⟨g.rootStart, g.rootSectors, 0, g.rootSectors * g.sector⟩)
  | none => none

/-! ## Why that is right -/

theorem ofNat_toNat {x : Nat} (h : x < 2 ^ 64) : (UInt64.ofNat x).toNat = x := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem shown_did {r : Room} {v : Volume} {g : Geometry} (h : shown r v = some g) :
    (r.boot v).answer (r.sizes v) = some g ∧ Sound v.sectors g ∧
      v = g.volume v.sectors v.byte := by
  unfold shown at h
  by_cases c : v.sectors < 2 ^ 64 ∧ v.sectorSize < 2 ^ 64
  case neg => rw [ite_eq_right c] at h; cases h
  rw [ite_eq_left c, opener_kept.equal] at h
  show Boot.answer _ _ = _ ∧ _
  dsimp only at h
  cases e : (r.boot v).answer (r.sizes v) with
  | none => rw [e] at h; cases h
  | some g' =>
    rw [e] at h
    dsimp only at h
    split at h
    case isFalse => cases h
    next same =>
      cases h
      refine ⟨rfl, ?_, same⟩
      have s := (Spec.Fat.opened_sound e).1
      unfold Room.boot at s
      dsimp only at s
      rwa [ofNat_toNat c.1] at s

/-- A call that goes on with a part of the table as it is on the disk, or with none. -/
def Holds (g : Geometry) (byte : Nat → UInt8) (c : Call) : Prop :=
  ∃ number size table, c = .follow number size table ∧
    (bytes size.toNat table = g.part byte number.toNat ∨
      ∀ x < g.clusters + 2, g.at_ x / window ≠ number.toNat)

theorem holds_bare {blocks : Nat} {g : Geometry} (s : Sound blocks g) (byte : Nat → UInt8) :
    Holds g byte bare := by
  refine ⟨_, _, _, rfl, .inr fun x hx e => ?_⟩
  have := s.clusters
  have : x * g.bits ≤ 0xffffff7 * 32 :=
    Nat.mul_le_mul (by omega) (by rcases s.bits with b | b | b <;> omega)
  have a : g.at_ x ≤ x * g.bits := Nat.div_le_self _ _
  have b : g.at_ x / window ≤ g.at_ x := Nat.div_le_self _ _
  have c : (0xffffffffffffffff : UInt64).toNat = 18446744073709551615 := rfl
  omega

theorem holds_held {blocks : Nat} {g : Geometry} (s : Sound blocks g) (byte : Nat → UInt8)
    {number : Nat} (h : number < 2 ^ 32) :
    Holds g byte (held (g.volume blocks byte) number (g.windowFirst number)
      (g.windowCount number)) := by
  obtain ⟨-, -, -, -, one⟩ := sound_sizes s
  have small : g.windowCount number * g.sector ≤ window := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) ?_
    exact Nat.le_of_eq one
  have w : window = 8192 := rfl
  refine ⟨_, _, _, rfl, .inl ?_⟩
  show bytes (UInt64.ofNat (g.windowCount number * g.sector)).toNat _ = _
  rw [ofNat_toNat (by omega), ofNat_toNat (by omega)]
  rfl

theorem follow_finished {g : Geometry} {number most : Nat} {table : Bytes} {k : Walk}
    (h : k.finished = true) : g.follow number table (most + 1) k = .finished k := by
  rw [Geometry.follow]; exact ite_eq_left h

theorem plays_push (g : Geometry) (calls : List Call) (c : Call) :
    plays g (calls ++ [c]) = c.next g (plays g calls) := by
  unfold plays; rw [List.foldl_append]; rfl

/-- One call that goes on, by the specification. -/
theorem told_follow {r : Room} {v : Volume} {g : Geometry} (h : shown r v = some g)
    {calls : List Call} {k : Walk} (hk : (plays g calls).walk = some k) (number size : UInt64)
    (table : Nat → UInt8) :
    let c := Call.follow number size table
    let next := g.follow number.toNat (bytes size.toNat table) Spec.Fat.links k
    follower.running (r.sizes v) (r.boot v, calls, c) = next ∧
    ((plays g (calls ++ [c])).walk = match next with
      | .run _ go => some go
      | .table _ _ _ go => some go
      | .finished at_ => some at_
      | .refused => none) := by
  dsimp only
  rw [(told_did _ _ _ _).1, plays_push]
  unfold tells
  rw [(shown_did h).1]
  unfold Call.next
  dsimp only
  rw [hk]
  dsimp only
  cases g.follow number.toNat (bytes size.toNat table) Spec.Fat.links k <;> exact ⟨rfl, rfl⟩

theorem links_succ : Spec.Fat.links = 8388607 + 1 := rfl

/-- Whatever `drive` reads is right, from any walk on. -/
theorem drive_did {r : Room} {blocks : Nat} {g : Geometry} {byte : Nat → UInt8}
    (h : shown r (g.volume blocks byte) = some g) {start offset : Nat} :
    ∀ {most : Nat} {calls : List Call} {c : Call} {k : Walk} {l : List Nat} {sofar : Read}
      {k' : Walk} {done : Read},
      (plays g calls).walk = some k → Holds g byte c →
      (k.finished = false ∧ Going g (g.volume blocks byte) start offset k l sofar ∨
        k.finished = true ∧ Done g (g.volume blocks byte) start offset k.to k l sofar) →
      drive r (g.volume blocks byte) most calls c sofar = some (k', done) →
      ∃ l', k'.directory = k.directory ∧ k'.finished = true ∧
        Done g (g.volume blocks byte) start offset k.to k' l' done := by
  have s : Sound blocks g := (shown_did h).2.1
  intro most
  induction most with
  | zero => intro _ _ _ _ _ _ _ _ _ _ e; exact absurd e nofun
  | succ most ih =>
    intro calls c k l sofar k' done hk hc hs e
    obtain ⟨number, size, table, rfl, ht⟩ := hc
    obtain ⟨t1, t2⟩ := told_follow h hk number size table
    rw [drive, t1] at e
    rcases hs with ⟨hf, go⟩ | ⟨hf, over⟩
    · have n := Spec.Fat.follow_right s ht (most := Spec.Fat.links) hf go
      generalize g.follow number.toNat (bytes size.toNat table) Spec.Fat.links k = next at t2 e n
      cases next with
      | run x k2 =>
        dsimp only at t2 e
        obtain ⟨n1, n2, l2, n3⟩ := n
        obtain ⟨l3, a, b, d⟩ := ih t2 ⟨_, _, _, rfl, ht⟩ (n2 ▸ n3) e
        exact ⟨l3, a.trans n1, b, n2 ▸ d⟩
      | table n first count k2 =>
        dsimp only at t2 e
        obtain ⟨rfl, rfl, n1, n2, n3, n4, n5, l2, n6⟩ := n
        have n7 : Going g (g.volume blocks byte) start offset k2 l2
            (Spec.Fat.look sofar (g.windowFirst n) (g.windowCount n)) :=
          { n6 with length := n6.length, right := n6.right.look n2 }
        obtain ⟨l3, a, b, d⟩ := ih t2 (holds_held s byte n1) (.inl ⟨n5, n7⟩) e
        exact ⟨l3, a.trans n3, b, n4 ▸ d⟩
      | finished _ => exact n.elim
      | refused => cases e
    · rw [links_succ, follow_finished hf] at e
      cases e
      exact ⟨l, rfl, hf, over⟩

theorem shown_volume {r : Room} {v : Volume} (h : (shown r v).isSome = true) :
    ∃ g blocks byte, v = g.volume blocks byte ∧ shown r v = some g ∧ Sound blocks g := by
  obtain ⟨g, e⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨-, b, c⟩ := shown_did e
  exact ⟨g, _, _, c, e, b⟩

theorem right_nothing {v : Volume} (offset : Nat) : Right v offset [] nothing :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => nomatch h⟩

/-- Going on from a place that was reached before is right too. The first case is that nothing
was asked for. Otherwise the place that is told was reached as well, so the next read may go on
from there. -/
theorem resuming_did {r : Room} {v : Volume} {f : File} {index cluster offset length : Nat}
    {l : List Nat} (hp : Spec.Fat.Path v f.first l cluster) (hl : l.length = index) {k : Walk}
    {done : Read} (h : resuming r v f index cluster offset length = some (k, done)) :
    (min (offset + length) f.size ≤ offset ∧ k.index = 0 ∧ k.cluster = f.first ∧ done = nothing) ∨
    ∃ l', Spec.Fat.Path v f.first l' k.cluster ∧ l'.length = k.index ∧ v.IsData k.cluster ∧
      Right v offset (l' ++ [k.cluster]) done ∧
      offset + done.bytes.length = min (offset + length) f.size ∧
      k.index * v.clusterSize ≤ min (offset + length) f.size := by
  unfold resuming at h
  split at h
  case isFalse => cases h
  next c =>
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := c
  obtain ⟨g, blocks, byte, rfl, e, s⟩ := shown_volume c0
  have hk : (plays g (r.before ++ [.file (UInt64.ofNat f.first) (UInt64.ofNat f.size)
      (UInt64.ofNat index) (UInt64.ofNat cluster) (UInt64.ofNat offset)
      (UInt64.ofNat length)])).walk = some (g.file f.first f.size index cluster offset length) := by
    rw [plays_push]
    show some (g.file _ _ _ _ _ _) = _
    rw [ofNat_toNat (by omega), ofNat_toNat (by omega), ofNat_toNat (by omega),
      ofNat_toNat (by omega), ofNat_toNat c5, ofNat_toNat c6]
  generalize r.before ++ [_] = calls at hk h
  unfold Geometry.file at hk
  dsimp only at hk
  rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2, Nat.mod_eq_of_lt c4] at hk
  have cpos : 0 < g.cluster := Nat.mul_pos s.each.1 (by have := sector_le s.sector; omega)
  have fin : ∀ {k0 : Walk} {l0 : List Nat}, k0.directory = false → k0.finished = false →
      k0.to = min (offset + length) f.size → (plays g calls).walk = some k0 →
      Going g (g.volume blocks byte) f.first offset k0 l0 nothing →
      ∃ l', Spec.Fat.Path (g.volume blocks byte) f.first l' k.cluster ∧ l'.length = k.index ∧
        (g.volume blocks byte).IsData k.cluster ∧
        Right (g.volume blocks byte) offset (l' ++ [k.cluster]) done ∧
        offset + done.bytes.length = min (offset + length) f.size ∧
        k.index * (g.volume blocks byte).clusterSize ≤ min (offset + length) f.size := by
    intro k0 l0 h1 h2 h3 h4 h5
    obtain ⟨l', a, b, d⟩ := drive_did e h4 (holds_bare s byte) (.inl ⟨h2, h5⟩) h
    have x := d.file (a.trans h1)
    rw [h3] at x
    exact ⟨l', d.path, d.index, d.data, d.right, x.1, x.2⟩
  by_cases a : min (offset + length) f.size ≤ offset
  · rw [ite_eq_left a] at hk
    obtain ⟨number, size, table, hb, ht⟩ := holds_bare s byte
    obtain ⟨t1, -⟩ := told_follow e hk number size table
    rw [hb, asks, show 2 ^ 25 = 33554431 + 1 from rfl, drive, t1, links_succ, follow_finished rfl] at h
    cases h
    exact .inl ⟨a, rfl, rfl, rfl⟩
  rw [ite_eq_right a] at hk
  by_cases b : index ≤ offset / g.cluster
  · rw [ite_eq_left b] at hk
    refine .inr (fin rfl rfl rfl hk ⟨hp, hl, ⟨Nat.le_refl _, by simp⟩, fun j hj => ?_,
      .inr ⟨rfl, b⟩, rfl, ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => nomatch h⟩,
      fun _ => ⟨Nat.not_le.mp a, ?_⟩, nofun⟩)
    · dsimp only at hj; omega
    · exact Nat.lt_of_le_of_lt ((Nat.le_div_iff_mul_le cpos).mp b) (Nat.not_le.mp a)
  · rw [ite_eq_right b] at hk
    refine .inr (fin (l0 := []) rfl rfl rfl hk ⟨.none, rfl, ⟨Nat.le_refl _, by simp⟩,
      fun j hj => ?_, .inr ⟨rfl, Nat.zero_le _⟩, rfl, right_nothing _,
      fun _ => ⟨Nat.not_le.mp a, ?_⟩, nofun⟩)
    · dsimp only at hj; omega
    · dsimp only; omega

/-- Reading files is safe, whatever the volume holds. -/
theorem reading_kept (r : Room) : LeanBoot.Fat.FilePromise (reading r) := by
  have all : ∀ {v f offset length done}, reading r v f offset length = some done →
      ∃ (k : Walk) (x : Read), done = { x with links := k.index } ∧
        ((min (offset + length) f.size ≤ offset ∧ k.index = 0 ∧ k.cluster = f.first ∧ x = nothing) ∨
        ∃ l', Spec.Fat.Path v f.first l' k.cluster ∧ l'.length = k.index ∧ v.IsData k.cluster ∧
          Right v offset (l' ++ [k.cluster]) x ∧
          offset + x.bytes.length = min (offset + length) f.size ∧
          k.index * v.clusterSize ≤ min (offset + length) f.size) := by
    intro v f offset length done h
    obtain ⟨⟨k, x⟩, a, b⟩ := Option.map_eq_some_iff.mp h
    exact ⟨k, x, b.symm, resuming_did .none rfl a⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v f offset length done hc h
    obtain ⟨k, x, rfl, ⟨-, a, -, -⟩ | ⟨l, -, -, -, -, -, a⟩⟩ := all h
    · exact a ▸ Nat.zero_le _
    · exact Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hc).mpr a)
  · intro v f offset length done h
    obtain ⟨k, x, rfl, ⟨-, -, -, rfl⟩ | ⟨l, -, -, -, a, -, -⟩⟩ := all h
    · exact fun _ h => nomatch h
    · exact a.sectors
  · intro v f offset length done h
    obtain ⟨k, x, rfl, ⟨a, -, -, rfl⟩ | ⟨l, -, -, -, -, a, -⟩⟩ := all h
    · show 0 = _; omega
    · dsimp only; omega
  · intro v f offset length done hc h some_
    obtain ⟨k, x, rfl, ⟨-, -, -, rfl⟩ | ⟨l, a, b, c, d, -, -⟩⟩ := all h
    · exact absurd rfl some_
    · exact ⟨_, a.chain c, by simp [b], d.bytes⟩

theorem directory_did {r : Room} {v : Volume} {first : Nat} {done : Read}
    (h : directory r v first = some done) : ∃ (k : Walk) (l : List Nat) (x : Read),
      done = { x with links := k.index + 1 } ∧ Spec.Fat.Path v first l k.cluster ∧
      l.length = k.index ∧ v.IsData k.cluster ∧ Right v 0 (l ++ [k.cluster]) x ∧
      v.isEnd (v.table k.cluster) = true ∧ x.bytes.length = (k.index + 1) * v.clusterSize ∧
      (k.index + 1) * v.clusterSize ≤ 2 ^ 21 := by
  unfold directory at h
  split at h
  case isFalse => cases h
  next c =>
  obtain ⟨c0, c1⟩ := c
  obtain ⟨g, blocks, byte, rfl, e, s⟩ := shown_volume c0
  obtain ⟨⟨k, x⟩, a, b⟩ := Option.map_eq_some_iff.mp h
  have hk : (plays g (r.before ++ [.directory (UInt64.ofNat first)])).walk =
      some ⟨true, first, 0, first, 0, 0, false⟩ := by
    rw [plays_push]
    show some (Spec.Fat.directory _) = _
    rw [ofNat_toNat (by omega)]
    unfold Spec.Fat.directory
    rw [Nat.mod_eq_of_lt c1]
  obtain ⟨l, d1, d2, d⟩ := drive_did (l := []) (start := first) (offset := 0) e hk
    (holds_bare s byte) (.inl ⟨rfl, ⟨.none, rfl, ⟨Nat.le_refl _, by simp⟩,
      fun j hj => by dsimp only at hj; omega, .inr ⟨rfl, Nat.zero_le _⟩, rfl, right_nothing _,
      nofun, fun _ => by simp⟩⟩) a
  obtain ⟨t1, t2, t3⟩ := d.tree d1
  rw [Nat.zero_add] at t2
  exact ⟨k, l, x, b.symm, d.path, d.index, d.data, d.right, t1, t2, t3⟩

theorem root_did {r : Room} {v : Volume} {done : Read} (h : root r v = some done) :
    ∃ g blocks byte, v = g.volume blocks byte ∧ Sound blocks g ∧ 0 < g.rootSectors ∧
      done = Spec.Fat.add v nothing ⟨g.rootStart, g.rootSectors, 0, g.rootSectors * g.sector⟩ := by
  unfold root at h
  cases e : shown r v with
  | none => rw [e] at h; cases h
  | some g =>
    rw [e] at h
    dsimp only at h
    split at h
    case isTrue => cases h
    next n =>
      cases h
      obtain ⟨-, s, c⟩ := shown_did e
      exact ⟨g, _, _, c, s, Nat.pos_of_ne_zero n, rfl⟩

/-- Reading directories is safe, whatever the volume holds. -/
theorem directory_kept (r : Room) : LeanBoot.Fat.DirectoryPromise (directory r) (root r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v first done hc h
    obtain ⟨k, l, x, rfl, -, -, -, -, -, -, a⟩ := directory_did h
    exact Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hc).mpr a)
  · intro v first done h
    rcases h with h | h
    · obtain ⟨k, l, x, rfl, -, -, -, -, -, a, b⟩ := directory_did h
      exact Nat.le_trans (Nat.le_of_eq a) b
    · obtain ⟨g, blocks, byte, rfl, s, -, rfl⟩ := root_did h
      simpa [Spec.Fat.add, nothing, Spec.Fat.directoryMost] using s.rootMost
  · intro v first done h
    rcases h with h | h
    · obtain ⟨k, l, x, rfl, -, -, -, a, -⟩ := directory_did h
      exact a.sectors
    · obtain ⟨g, blocks, byte, rfl, s, -, rfl⟩ := root_did h
      intro n hn
      have h1 := s.root
      have h2 := s.data
      simp only [Spec.Fat.add, nothing, List.nil_append, List.mem_map, List.mem_range] at hn
      obtain ⟨i, hi, rfl⟩ := hn
      show _ < blocks
      omega
  · intro v first done hc h
    obtain ⟨k, l, x, rfl, a, b, c, d, e, f, -⟩ := directory_did h
    refine ⟨_, a.chain c, ⟨k.cluster, by simp, e⟩, by simp [b], by simp [b, f], fun i hi => ?_⟩
    have := d.bytes i hi
    rwa [Nat.zero_add] at this
  · intro v done h
    obtain ⟨g, blocks, byte, rfl, s, pos, rfl⟩ := root_did h
    have l := sector_le s.sector
    refine ⟨Nat.mul_pos pos (by omega), by simp [Spec.Fat.add, nothing]; rfl, rfl,
      fun i hi => ⟨?_, fun _ => ?_⟩⟩
    · simp only [Spec.Fat.add, nothing, List.nil_append, List.length_map, List.length_range] at hi ⊢
      rw [List.getElem?_map, List.getElem?_range hi]
      rfl
    · simp only [Spec.Fat.add, nothing, List.nil_append, List.length_map, List.length_range,
        List.mem_map, List.mem_range] at hi ⊢
      refine ⟨i / g.sector, (Nat.div_lt_iff_lt_mul (by omega)).mpr hi, ?_⟩
      show _ = (g.rootStart * g.sector + i) / g.sector
      rw [Nat.add_comm (_ * _), Nat.add_mul_div_right _ _ (by omega), Nat.add_comm]

end LeanBoot.Core.Fat
