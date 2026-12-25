-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.Mapping

/-!
# Page mapping: which regions have tables

Nothing here is about the running code. `whole` is the list of all tables, the first included.
Entry `i` of a table is either undivided, and then all its pages are used alike, or it has a
table of its own. A range whose edges are cut meets every undivided entry in all of its pages or
in none.
-/

namespace LeanBoot.Spec.Mapping

open LeanBoot.Mapping

/-- All tables: that of everything, and those of regions. -/
def whole (regions : List (Nat × Nat)) : List (Nat × Nat) := (0, 2 ^ 18) :: regions

/-- A region that can get a table, if those of `l` have one. -/
def Fit (l : List (Nat × Nat)) (r : Nat × Nat) : Prop :=
  r.1 < 2 ^ 27 ∧ (r.2 = 512 ∧ r.1 % 2 ^ 18 = 0 ∨
    r.2 = 1 ∧ r.1 % 512 = 0 ∧ (r.1 / 2 ^ 18 * 2 ^ 18, 512) ∈ l)

/-- What every list of tables has. -/
structure Shaped (l : List (Nat × Nat)) : Prop where
  /-- No region has two. -/
  once : l.Nodup
  /-- Each is a region that can have one. -/
  each : ∀ r ∈ l, r = (0, 2 ^ 18) ∨ Fit l r

/-- The first page of entry `i`. -/
def page (r : Nat × Nat) (i : Nat) : Nat := r.1 + i * r.2

/-- The entry has no table of its own. -/
def Undivided (l : List (Nat × Nat)) (r : Nat × Nat) (i : Nat) : Prop :=
  r.2 = 1 ∨ (page r i, r.2 / 512) ∉ l

/-- The pages of an undivided entry are used alike. -/
def Even (l : List (Nat × Nat)) (access : Nat → Access) : Prop :=
  ∀ r ∈ l, ∀ i < 512, Undivided l r i → ∀ p, page r i ≤ p → p < page r i + r.2 →
    access p = access (page r i)

/-- An edge divides only regions that have a table. -/
def Cut (l : List (Nat × Nat)) (edge : Nat) : Prop :=
  (edge % 2 ^ 18 ≠ 0 → (edge / 2 ^ 18 * 2 ^ 18, 512) ∈ l) ∧
    (edge % 512 ≠ 0 → (edge / 512 * 512, 1) ∈ l)

theorem shaped_whole : Shaped (whole []) :=
  ⟨by simp [whole], fun r h => .inl (by simpa [whole] using h)⟩

variable {l l' : List (Nat × Nat)} {r : Nat × Nat} {access : Nat → Access}

theorem Fit.mono (h : Fit l r) (s : ∀ r ∈ l, r ∈ l') : Fit l' r :=
  ⟨h.1, h.2.imp id fun h => ⟨h.1, h.2.1, s _ h.2.2⟩⟩

theorem Shaped.sizes (s : Shaped l) (h : r ∈ l) : r.1 < 2 ^ 27 ∧
    (r.2 = 1 ∧ r.1 % 512 = 0 ∨ r.2 = 512 ∧ r.1 % 2 ^ 18 = 0 ∨ r.2 = 2 ^ 18 ∧ r.1 = 0) := by
  rcases s.each r h with rfl | ⟨h, h' | h'⟩
  · exact ⟨by decide, .inr (.inr ⟨rfl, rfl⟩)⟩
  · exact ⟨h, .inr (.inl h')⟩
  · exact ⟨h, .inl ⟨h'.1, h'.2.1⟩⟩

theorem Shaped.page_lt (s : Shaped l) (h : r ∈ l) {i : Nat} (hi : i < 512) :
    page r i + r.2 ≤ 2 ^ 27 ∧ page r i % r.2 = 0 := by
  obtain ⟨a, b⟩ := s.sizes h
  unfold page
  rcases b with ⟨b, c⟩ | ⟨b, c⟩ | ⟨b, c⟩ <;> rw [b] <;> omega

/-- Only one entry can have a table for this region. -/
theorem Shaped.parent (s : Shaped l) {a b : Nat × Nat} (ha : a ∈ l) (hb : b ∈ l) {i j : Nat}
    (hi : i < 512) (hj : j < 512) (h : a.2 ≠ 1) (h' : b.2 ≠ 1) (e : page a i = page b j)
    (e' : a.2 / 512 = b.2 / 512) : a = b ∧ i = j := by
  obtain ⟨-, a2⟩ := s.sizes ha
  obtain ⟨-, b2⟩ := s.sizes hb
  unfold page at e
  rcases a2 with ⟨x, -⟩ | ⟨x, y⟩ | ⟨x, y⟩ <;> rcases b2 with ⟨x', -⟩ | ⟨x', y'⟩ | ⟨x', y'⟩ <;>
    first
    | exact absurd x h
    | exact absurd x' h'
    | (rw [x, x'] at e'; exact absurd e' (by decide))
    | (rw [x, x'] at e
       exact ⟨Prod.ext (by omega) (x.trans x'.symm), by omega⟩)

/-- Where the entry is that a new table of a region belongs to. -/
theorem Fit.above (h : Fit l r) (root : (0, 2 ^ 18) ∈ l) :
    ∃ a ∈ l, a = (r.1 / (r.2 * 512 * 512) * (r.2 * 512 * 512), r.2 * 512) ∧
      r.1 / (r.2 * 512) % 512 < 512 ∧ page a (r.1 / (r.2 * 512) % 512) = r.1 ∧ a.2 / 512 = r.2 := by
  obtain ⟨h, ⟨x, y⟩ | ⟨x, y, z⟩⟩ := h
  · refine ⟨_, root, ?_, Nat.mod_lt _ (by decide), ?_, ?_⟩ <;> simp only [page, x]
    all_goals first | omega | (refine Prod.ext ?_ rfl; dsimp only; omega)
  · refine ⟨_, z, ?_, Nat.mod_lt _ (by decide), ?_, ?_⟩ <;> simp only [page, x]
    all_goals first | omega | (refine Prod.ext ?_ rfl; dsimp only; omega)

/-- The entries of a region that has no table yet have none either. -/
theorem Shaped.fresh (s : Shaped l) (h : Fit l r) (new : r ∉ l) {i : Nat} (hi : i < 512) :
    Undivided (l ++ [r]) r i := by
  obtain ⟨h, ⟨x, y⟩ | ⟨x, -⟩⟩ := h
  · refine .inr fun m => ?_
    rw [x] at m
    rcases List.mem_append.mp m with m | m
    · rcases s.each _ m with e | ⟨-, e | ⟨-, -, e⟩⟩
      · exact absurd (congrArg Prod.snd e) (show (1 : Nat) ≠ 2 ^ 18 by decide)
      · exact absurd e.1 (show (1 : Nat) ≠ 512 by decide)
      · refine new ?_
        have : (page r i / 2 ^ 18 * 2 ^ 18, 512) = r := by
          refine Prod.ext ?_ x.symm
          simp only [page, x]; omega
        exact this ▸ e
    · have := congrArg Prod.snd (List.mem_singleton.mp m)
      rw [x] at this; exact absurd this (show (1 : Nat) ≠ 512 by decide)
  · exact .inl x

theorem Shaped.add (s : Shaped l) (h : Fit l r) (new : r ∉ l) : Shaped (l ++ [r]) where
  once := List.nodup_append.mpr ⟨s.once, by simp, fun a ha b hb e => by
    rw [List.mem_singleton.mp hb] at e; exact new (e ▸ ha)⟩
  each a ha := by
    have up : ∀ r' ∈ l, r' ∈ l ++ [r] := fun _ h => List.mem_append_left _ h
    rcases List.mem_append.mp ha with ha | ha
    · exact (s.each a ha).imp id (·.mono up)
    · cases List.mem_singleton.mp ha; exact .inr (h.mono up)

/-- The pages of a region without a table are used alike. -/
theorem Even.region (e : Even l access) (h : Fit l r) (root : (0, 2 ^ 18) ∈ l) (new : r ∉ l) :
    ∀ p, r.1 ≤ p → p < r.1 + r.2 * 512 → access p = access r.1 := by
  obtain ⟨a, ha, a', lt, pg, sz⟩ := h.above root
  intro p h1 h2
  have := e a ha _ lt (.inr (by rw [pg, sz]; exact new)) p (by rw [pg]; exact h1)
    (by rw [pg, a']; exact h2)
  rwa [pg] at this

theorem Even.add (e : Even l access) (h : Fit l r) (root : (0, 2 ^ 18) ∈ l) (new : r ∉ l) :
    Even (l ++ [r]) access := by
  intro a ha i hi u p h1 h2
  rcases List.mem_append.mp ha with ha | ha
  · exact e a ha i hi (u.imp id fun u m => u (List.mem_append_left _ m)) p h1 h2
  · cases List.mem_singleton.mp ha
    have q := e.region h root new
    have : i.succ * r.2 ≤ 512 * r.2 := Nat.mul_le_mul_right _ hi
    have := Nat.succ_mul i r.2
    unfold page at *
    rw [q p (by omega) (by omega), q (r.1 + i * r.2) (by omega) (by omega)]

/-- A cut edge is never inside an undivided entry. -/
theorem Shaped.beside (s : Shaped l) {edge : Nat} (c : Cut l edge) (h : r ∈ l) {i : Nat}
    (u : Undivided l r i) : edge ≤ page r i ∨ page r i + r.2 ≤ edge := by
  obtain ⟨-, x⟩ := s.sizes h
  refine Classical.byContradiction fun n => ?_
  rcases x with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
  · omega
  · refine (u.resolve_left (by omega)) ?_
    rw [x]
    have := c.2 (by unfold page at n; rw [x] at n; omega)
    rwa [show edge / 512 * 512 = page r i by unfold page at n ⊢; rw [x] at n ⊢; omega] at this
  · refine (u.resolve_left (by omega)) ?_
    rw [x]
    have := c.1 (by unfold page at n; rw [x] at n; omega)
    rwa [show edge / 2 ^ 18 * 2 ^ 18 = page r i by unfold page at n ⊢; rw [x] at n ⊢; omega] at this

/-- After a change between cut edges, undivided entries are still used alike. -/
theorem Even.fill (e : Even l access) (s : Shaped l) {first last : Nat} (a : Access)
    (c : Cut l first) (c' : Cut l last) :
    Even l (fun p => if first ≤ p ∧ p < last then a else access p) := by
  intro r h i hi u p h1 h2
  have x := s.beside c h u
  have y := s.beside c' h u
  have q := e r h i hi u p h1 h2
  dsimp only
  by_cases g : first ≤ p ∧ p < last
  · rw [ite_eq_left g, ite_eq_left (by omega)]
  · rw [ite_eq_right g, ite_eq_right (by omega), q]

/-! ## Giving tables -/

variable {room : Nat} {regions : List (Nat × Nat)}

/-- What giving tables leaves, and whether there was room. -/
structure Gave (regions : List (Nat × Nat)) (access : Nat → Access)
    (x : List (Nat × Nat) × Bool) : Prop where
  /-- It is well shaped. -/
  shaped : Shaped (whole x.1)
  /-- Undivided entries are used alike. -/
  even : Even (whole x.1) access
  /-- No table went. -/
  more : ∀ r ∈ whole regions, r ∈ whole x.1
  /-- The new ones come after the old. -/
  behind : whole regions <+: whole x.1

theorem mem_whole {r : Nat × Nat} (h : r.2 ≠ 2 ^ 18) : r ∈ whole regions ↔ r ∈ regions := by
  unfold whole
  rw [List.mem_cons]
  exact ⟨fun h' => h'.resolve_left fun e => h (e ▸ rfl), .inr⟩

theorem Fit.size (h : Fit l r) : r.2 ≠ 2 ^ 18 := by
  obtain ⟨-, h | h⟩ := h <;> rw [h.1] <;> decide

theorem give_gave (s : Shaped (whole regions)) (e : Even (whole regions) access)
    (h : Fit (whole regions) r) : Gave regions access (give room regions r) ∧
      ((give room regions r).2 = true → r ∈ whole (give room regions r).1) := by
  unfold give
  split
  next m => exact ⟨⟨s, e, fun _ h => h, List.prefix_refl _⟩, fun _ => (mem_whole h.size).mpr m⟩
  next m =>
    have m := mt (mem_whole h.size).mp m
    split
    · exact ⟨⟨s.add h m, e.add h (by simp [whole]) m, fun _ h => List.mem_append_left [r] h,
        List.prefix_append _ _⟩,
        fun _ => List.mem_append_right (whole regions) (List.mem_singleton.mpr rfl)⟩
    · exact ⟨⟨s, e, fun _ h => h, List.prefix_refl _⟩, nofun⟩

theorem fit_large {edge : Nat} (h : edge ≤ 2 ^ 27) (n : edge % 2 ^ 18 ≠ 0) :
    Fit l (edge / 2 ^ 18 * 2 ^ 18, 512) := ⟨by dsimp only; omega, .inl ⟨rfl, by omega⟩⟩

theorem fit_small {edge : Nat} (h : edge ≤ 2 ^ 27) (n : edge % 512 ≠ 0)
    (m : (edge / 2 ^ 18 * 2 ^ 18, 512) ∈ l) : Fit l (edge / 512 * 512, 1) :=
  ⟨by dsimp only; omega, .inr ⟨rfl, by omega, by
    rwa [show edge / 512 * 512 / 2 ^ 18 * 2 ^ 18 = edge / 2 ^ 18 * 2 ^ 18 by omega]⟩⟩

theorem cut_gave (s : Shaped (whole regions)) (e : Even (whole regions) access) {edge : Nat}
    (h : edge ≤ 2 ^ 27) : Gave regions access (cut room regions edge) ∧
      ((cut room regions edge).2 = true → Cut (whole (cut room regions edge).1) edge) := by
  unfold cut
  dsimp only
  split
  next n => exact ⟨⟨s, e, fun _ h => h, List.prefix_refl _⟩, fun _ => ⟨fun h => absurd n h, fun h => by omega⟩⟩
  next n =>
    obtain ⟨g, m⟩ := give_gave (room := room) s e (fit_large h n)
    split
    next n' => exact ⟨g, fun t => ⟨fun _ => m t, fun h => absurd n' h⟩⟩
    next n' =>
      split
      next t =>
        obtain ⟨g', m'⟩ := give_gave (room := room) g.shaped g.even (fit_small h n' (m t))
        exact ⟨⟨g'.shaped, g'.even, fun r h => g'.more r (g.more r h), g.behind.trans g'.behind⟩,
          fun t' => ⟨fun _ => g'.more _ (m t), fun _ => m' t'⟩⟩
      next t => exact ⟨⟨g.shaped, g.even, g.more, g.behind⟩, nofun⟩

theorem Cut.mono {edge : Nat} (c : Cut l edge) (h : ∀ r ∈ l, r ∈ l') : Cut l' edge :=
  ⟨fun n => h _ (c.1 n), fun n => h _ (c.2 n)⟩

theorem cuts_gave {edges : List Nat} : ∀ {regions}, Shaped (whole regions) →
    Even (whole regions) access → (∀ e ∈ edges, e ≤ 2 ^ 27) →
    Gave regions access (cuts room regions edges) ∧
      ((cuts room regions edges).2 = true →
        ∀ e ∈ edges, Cut (whole (cuts room regions edges).1) e) := by
  induction edges with
  | nil => exact fun s e _ => ⟨⟨s, e, fun _ h => h, List.prefix_refl _⟩, fun _ => nofun⟩
  | cons edge edges ih =>
    intro regions s e h
    obtain ⟨g, c⟩ := cut_gave (room := room) s e (h edge (by simp))
    unfold cuts
    dsimp only
    split
    next t =>
      obtain ⟨g', c'⟩ := ih g.shaped g.even fun e m => h e (by simp [m])
      refine ⟨⟨g'.shaped, g'.even, fun r h => g'.more r (g.more r h), g.behind.trans g'.behind⟩, fun t' e m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact (c t).mono g'.more
      · exact c' t' e m
    next t => exact ⟨⟨g.shaped, g.even, g.more, g.behind⟩, nofun⟩

/-- Edges that are cut already need no table. -/
theorem cut_again {edge : Nat} (c : Cut (whole regions) edge) :
    cut room regions edge = (regions, true) := by
  have a : edge % 2 ^ 18 ≠ 0 → (edge / 2 ^ 18 * 2 ^ 18, 512) ∈ regions := fun n =>
    (mem_whole (show 512 ≠ 2 ^ 18 by decide)).mp (c.1 n)
  have b : edge % 512 ≠ 0 → (edge / 512 * 512, 1) ∈ regions := fun n =>
    (mem_whole (show 1 ≠ 2 ^ 18 by decide)).mp (c.2 n)
  unfold cut
  dsimp only
  split
  next => rfl
  next n =>
    have x : give room regions (edge / 2 ^ 18 * 2 ^ 18, 512) = (regions, true) := ite_eq_left (a n)
    rw [x]
    split
    next => rfl
    next n' => exact ite_eq_left (b n')

end LeanBoot.Spec.Mapping
