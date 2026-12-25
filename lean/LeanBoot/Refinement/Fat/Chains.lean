-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Fat.Opened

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
