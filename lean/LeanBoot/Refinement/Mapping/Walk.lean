-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Mapping.Look

/-!
# Page mapping: what the caller stores, and what the processor finds

`carry` is what the caller does after each call. Then every table is linked, and the walk that
the architecture defines finds for each address what the state says of its page.
-/

namespace LeanBoot.Core.Mapping

open LeanBoot.Mapping LeanBoot.Spec.Mapping

variable {w : UInt64} {m m' : Mem w} {base n : Nat} {l : List (Nat × Nat)}
  {access : Nat → Access}

/-! ## What the caller stores -/

/-- Stores `v` at word `j`, if there is one. -/
def store (m : Mem w) (j v : UInt64) : Mem w :=
  if h : j.toNat < w.toNat then m.set j v h else m

theorem store_read {j v : UInt64} (h : j.toNat < w.toNat) (i : Nat) :
    (store m j v).read i = if i = j.toNat then v else m.read i := by
  unfold store; rw [dite_eq_left h, Mem.read_set]

/-- Puts the link of table `t` in its place. -/
noncomputable def join (m : Mem w) (t : Nat) : Mem w :=
  store m (m.read (32 + 4 * t + 2)) (m.read (32 + 4 * t + 3))

/-- Puts the links of all tables that the last call made in their places. -/
noncomputable def carry (m : Mem w) : Mem w :=
  (List.range' (m.read 3).toNat ((m.read 2).toNat - (m.read 3).toNat)).foldl join m

/-- What is true after the links of tables `n` to `k` are in their places. -/
structure Joined (m m' : Mem w) (base : Nat) (l : List (Nat × Nat)) (n k : Nat) : Prop where
  /-- Nothing before the tables changes. -/
  low : ∀ j < 1536, m'.read j = m.read j
  /-- There is no loop of the core's in it. -/
  rounds : m'.rounds = m.rounds
  /-- These entries are links now. -/
  linked : ∀ t r, l[t]? = some r → ∀ i < 512, r.2 ≠ 1 → ∀ u, n ≤ u → u < k →
    l[u]? = some (page r i, r.2 / 512) → cellAt m' t i = link base u
  /-- All others are as they were. -/
  others : ∀ t r, l[t]? = some r → ∀ i < 512,
    (∀ u, n ≤ u → u < k → r.2 ≠ 1 → l[u]? ≠ some (page r i, r.2 / 512)) →
    cellAt m' t i = cellAt m t i

theorem join_did (t : Tables m base l n access) (s : Shaped l) (h1 : 1 ≤ n) {k : Nat}
    (hn : n ≤ k) (hk : k < l.length) (j : Joined m m' base l n k) :
    Joined m (join m' k) base l n (k + 1) := by
  have rl := room_le w
  have fits := t.fits
  have rw_ := room_words w (by omega)
  have hr : l[k]? = some l[k] := List.getElem?_eq_getElem hk
  generalize l[k] = r at hr
  have root := t.root
  have f : Fit l r := (s.each r (get_mem hr)).resolve_left fun e => by
    have := get_once s hr (e ▸ root); omega
  obtain ⟨a, ha, a', il, pg, sz⟩ := f.above (get_mem root)
  obtain ⟨u, hu⟩ := mem_get ha
  have ul := get_lt hu
  have a1 : a.2 ≠ 1 := by
    rw [a']; dsimp only
    have := f.2
    omega
  generalize r.1 / (r.2 * 512) % 512 = i at il pg
  have child : (page a i, a.2 / 512) = r := Prod.ext pg sz
  obtain ⟨e1, e2⟩ := (t.links u a hu i il a1 k (child ▸ hr)).2 hn
  have rd : ∀ x, (join m' k).read x = if x = 1536 + 512 * u + i then link base k else m'.read x := by
    intro x
    unfold join
    rw [j.low _ (by omega), j.low _ (by omega), store_read (by omega), e1, e2]
  refine ⟨fun x hx => ?_, ?_, fun t' r' h' i' hi' ne v h1 h2 hv => ?_, fun t' r' h' i' hi' no => ?_⟩
  · rw [rd, ite_eq_right (by omega)]; exact j.low x hx
  · unfold join store
    split
    · exact (Mem.rounds_set ..).trans j.rounds
    · exact j.rounds
  · unfold cellAt
    rw [rd]
    by_cases q : v = k
    · subst q
      have e := Option.some.inj (hv.symm.trans hr)
      obtain ⟨rfl, rfl⟩ := s.parent (get_mem h') ha hi' il ne a1
        ((congrArg Prod.fst e).trans pg.symm) ((congrArg Prod.snd e).trans sz.symm)
      cases get_once s h' hu
      exact ite_eq_left rfl
    · rw [ite_eq_right fun e => ?_]
      · exact j.linked t' r' h' i' hi' ne v h1 (by omega) hv
      · have : t' = u := by omega
        subst this
        have : i' = i := by omega
        subst this
        cases Option.some.inj (h'.symm.trans hu)
        rw [child] at hv
        exact q (get_once s hv hr)
  · unfold cellAt
    rw [rd, ite_eq_right fun e => ?_]
    · exact j.others t' r' h' i' hi' fun v h1 h2 => no v h1 (by omega)
    · have : t' = u := by omega
      subst this
      have : i' = i := by omega
      subst this
      cases Option.some.inj (h'.symm.trans hu)
      exact no k hn (by omega) a1 (child ▸ hr)

theorem carry_did (t : Tables m base l n access) (s : Shaped l) (h1 : 1 ≤ n) (hn : n ≤ l.length)
    (h3 : (m.read 3).toNat = n) :
    Tables (carry m) base l l.length access ∧ Joined m (carry m) base l n l.length := by
  have all : ∀ c, n + c ≤ l.length → Joined m ((List.range' n c).foldl join m) base l n (n + c) := by
    intro c
    induction c with
    | zero => exact fun _ => ⟨fun _ _ => rfl, rfl, fun _ _ _ _ _ _ u _ _ => by omega, fun _ _ _ _ _ _ => rfl⟩
    | succ c ih =>
      intro h
      rw [List.range'_1_concat, List.foldl_append]
      exact join_did t s h1 (by omega) (by omega) (ih (by omega))
  have j := all (l.length - n) (by omega)
  rw [show n + (l.length - n) = l.length by omega] at j
  have e : carry m = (List.range' n (l.length - n)).foldl join m := by unfold carry; rw [h3, t.count]
  rw [← e] at j
  refine ⟨?_, j⟩
  have fits := t.fits
  have rl := room_le w
  exact {
    count := by rw [j.low 2 (by decide)]; exact t.count
    fits := fits
    root := t.root
    rows := fun u r h => by
      have := get_lt h
      rw [← t.rows u r h]; unfold rowOf; rw [j.low _ (by omega), j.low _ (by omega)]
    leaves := fun u r h i hi un => by
      rw [← t.leaves u r h i hi un]
      exact j.others u r h i hi fun v _ _ ne hv => (un.resolve_left ne) (get_mem hv)
    links := fun u r h i hi ne v hv => by
      refine ⟨fun vl => ?_, fun g => absurd (get_lt hv) (by omega)⟩
      by_cases q : v < n
      · rw [← (t.links u r h i hi ne v hv).1 q]
        exact j.others u r h i hi fun x h1 _ _ hx => by have := get_once s hv hx; omega
      · exact j.linked u r h i hi ne v (by omega) vl hv }

/-! ## What the processor finds -/

/-- The word at each address, if the words of `m` begin at `base`. -/
noncomputable def memoryOf (base : Nat) (m : Mem w) (address : Nat) : UInt64 :=
  if base ≤ address ∧ (address - base) % 8 = 0 then m.read ((address - base) / 8) else 0

/-- Where entry `i` of table `t` is. -/
def placeOf (base t i : Nat) : Nat := base + (t + 3) * 4096 + 8 * i

theorem memory_cell (t i : Nat) : memoryOf base m (placeOf base t i) = cellAt m t i := by
  unfold memoryOf placeOf cellAt
  rw [ite_eq_left (by omega)]
  congr 1
  omega

/-- An entry that is not used for anything else. -/
theorem entry_found {r : Nat × Nat} {i address : Nat} (h : page r i < 2 ^ 27)
    (z : r.2 = 1 ∨ r.2 = 512 ∨ r.2 = 2 ^ 18) (al : page r i % r.2 = 0) (a : Access)
    (h1 : page r i ≤ address / 4096) (h2 : address / 4096 < page r i + r.2) :
    (if field (entry (page r i) r.2 a) 0 1 = 0 then Walk.fault
      else leafEntry (entry (page r i) r.2 a) (r.2 * 4096) address) = a.shown address ∧
    (a ≠ .nothing → field (entry (page r i) r.2 a) 0 1 = 1 ∧
      field (entry (page r i) r.2 a) 1 1 = if r.2 = 1 then 1 else 0) := by
  by_cases n : a = .nothing
  · subst n
    rw [entry_nothing, ite_eq_left (by decide)]
    exact ⟨rfl, fun h => absurd rfl h⟩
  · have v := entry_valid (first := page r i) (size := r.2) h (by omega) n
    rw [ite_eq_right (by rw [v.1]; decide)]
    exact ⟨leafEntry_entry h z al n (by omega), fun _ => v⟩

/-- The walk finds what the state says, and reads only entries of these tables. -/
theorem walk_did (t : Tables m base l n access) (pl : 1 < l.length → Placed m base) (s : Shaped l)
    (ev : Even l access) (hn : l.length ≤ n) {address : Nat} : ∀ {level u : Nat} {r : Nat × Nat},
    l[u]? = some r → r.2 = 512 ^ level → r.1 ≤ address / 4096 →
    address / 4096 < r.1 + 512 * r.2 →
    walkFrom (memoryOf base m) address level (base + (u + 3) * 4096) =
      (access (address / 4096)).shown address ∧
    ∀ place ∈ placesFrom (memoryOf base m) address level (base + (u + 3) * 4096),
      ∃ v r i, l[v]? = some r ∧ i < 512 ∧ place = placeOf base v i := by
  intro level
  induction level with
  | zero =>
    intro u r h z h1 h2
    obtain ⟨z0, z1⟩ := s.sizes (get_mem h)
    have z' : r.2 = 1 := z
    have hi : address / 4096 % 512 < 512 := Nat.mod_lt _ (by decide)
    have al : r.1 % 512 = 0 := by omega
    have pg : page r (address / 4096 % 512) = address / 4096 := by unfold page; rw [z']; omega
    have e := t.leaves u r h _ hi (.inl z')
    obtain ⟨f, v⟩ := entry_found (r := r) (i := address / 4096 % 512) (address := address) (by omega)
      (.inl z') (by rw [z']; exact Nat.mod_one _) (access (address / 4096)) (by omega) (by omega)
    rw [pg] at e f v
    have mem : memoryOf base m (base + (u + 3) * 4096 + 8 * (address / 4096 % 512)) = _ :=
      (memory_cell u _).trans e
    refine ⟨?_, fun place hp => ⟨u, r, _, h, hi, List.mem_singleton.mp hp⟩⟩
    unfold walkFrom
    dsimp only
    rw [mem, ← f]
    by_cases no : access (address / 4096) = .nothing
    · rw [no, entry_nothing, ite_eq_right (by decide), ite_eq_left (by decide)]
    · obtain ⟨v0, v1⟩ := v no
      rw [ite_eq_left z'] at v1
      have k : field (entry (address / 4096) r.2 (access (address / 4096))) 0 2 = 3 := by
        simp only [field] at v0 v1 ⊢; omega
      rw [ite_eq_left k, ite_eq_right (by rw [v0]; decide), z', Nat.one_mul]
  | succ level ih =>
    intro u r h z h1 h2
    obtain ⟨z0, z1⟩ := s.sizes (get_mem h)
    have z2 : r.2 ≠ 1 := by
      rw [z, Nat.pow_succ]; have : 0 < 512 ^ level := Nat.pow_pos (by decide); omega
    have hi : address / (4096 * r.2) % 512 < 512 := Nat.mod_lt _ (by decide)
    generalize hj : address / (4096 * r.2) % 512 = i at hi
    have ps : page r i ≤ address / 4096 ∧ address / 4096 < page r i + r.2 := by
      unfold page
      rcases z1 with ⟨z1, -⟩ | ⟨z1, al⟩ | ⟨z1, al⟩
      · exact absurd z1 z2
      all_goals rw [z1] at hj h2 ⊢; omega
    obtain ⟨p1, p2⟩ := s.page_lt (get_mem h) hi
    have mem := memory_cell (m := m) (base := base) u i
    unfold placeOf at mem
    unfold walkFrom placesFrom
    dsimp only
    rw [← z, hj, mem]
    rcases t.reads pl s hn h hi with ⟨un, e, ne⟩ | ⟨v, -, hv, vr, e, y, pl⟩
    · obtain ⟨f, v⟩ := entry_found (address := address) (by omega) (by omega) p2
        (access (page r i)) ps.1 ps.2
      have same := ev r (get_mem h) i hi un _ ps.1 ps.2
      rw [← same] at e f v
      rw [e]
      have b : access (address / 4096) = .nothing ∨
          field (entry (page r i) r.2 (access (address / 4096))) 1 1 = 0 := by
        by_cases no : access (address / 4096) = .nothing
        · exact .inl no
        · have := (v no).2; rw [ite_eq_right z2] at this; exact .inr this
      constructor
      · rw [← f]
        rcases b with b | b
        · rw [b, entry_nothing, ite_eq_left (by decide), ite_eq_left (by decide)]
        · rw [b, ite_eq_left rfl, Nat.mul_comm]
      · rw [ite_eq_right]
        · intro place hp
          exact ⟨u, r, i, h, hi, by simpa [placeOf] using hp⟩
        · rcases b with b | b
          · rw [b, entry_nothing]; decide
          · simp only [field] at b ⊢; omega
    · obtain ⟨f0, f1, f2, f3, f4, f5⟩ := link_fields (t := v) pl.even (pl.fits vr)
      rw [e, f0, f1, f2, f3, f4, f5, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩,
        ite_eq_left rfl]
      have zz : r.2 / 512 = 512 ^ level := by rw [z, Nat.pow_succ]; omega
      obtain ⟨a, b⟩ := ih hv zz ps.1 (by dsimp only; omega)
      refine ⟨a, fun place hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨u, r, i, h, hi, rfl⟩
      · exact b place hp

/-- What the processor finds, from the first table on. -/
theorem finds_did (t : Tables m base l n access) (pl : 1 < l.length → Placed m base) (s : Shaped l)
    (ev : Even l access) (hn : l.length ≤ n) (high : ∀ p, 2 ^ 27 ≤ p → access p = .nothing)
    (address : Nat) :
    walk (memoryOf base m) (base + 12288) address = (access (address / 4096)).shown address := by
  unfold walk
  by_cases h : address < 2 ^ 39
  · rw [ite_eq_left h]
    exact (walk_did t pl s ev hn (level := 2) (u := 0) t.root rfl (Nat.zero_le _)
      (by dsimp only; omega)).1
  · rw [ite_eq_right h, high _ (by omega)]; rfl

end LeanBoot.Core.Mapping
