-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Hii.Lists
import LeanBoot.Refinement.Hii.Named

/-!
# A package in its list and by itself

A list is checked with its packages in it, and each is read by itself later. That is the same: every
place is moved by where the package starts. Bytes after the end of a package differ, and no answer
depends on them.
-/

namespace LeanBoot.Core.Hii

open LeanBoot.Spec.Hii (Block Walk walk texts wrong layouts)

variable {b c : Bytes} {p len : Nat}

/-- `c` has the bytes of `b` from `p` on, `len` of them. -/
def Within (b c : Bytes) (p len : Nat) : Prop := ∀ i < len, c.byte i = b.byte (p + i)

theorem Within.little (h : Within b c p len) : ∀ {k i : Nat}, i + k ≤ len → b.little (p + i) k = c.little i k := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro i lt
    simp only [Bytes.little]
    rw [h i (by omega), Nat.add_assoc, ih (by omega)]

theorem texts_same (h : Within b c p len) {stop wide also : Nat} (hs : stop ≤ len) :
    ∀ {turns count place : Nat}, texts b (p + stop) wide also turns count (p + place) =
      (texts c stop wide also turns count place).map (p + ·) := by
  intro turns
  induction turns with
  | zero => intros; rfl
  | succ turns ih =>
    intro count place
    rw [texts_succ, texts_succ]
    by_cases z : count = 0
    · rw [ite_eq_left z, ite_eq_left z]; rfl
    rw [ite_eq_right z, ite_eq_right z]
    by_cases d : stop < place + wide
    · rw [ite_eq_left (show p + stop < p + place + wide by omega), ite_eq_left d]; rfl
    rw [ite_eq_right (show ¬ p + stop < p + place + wide by omega), ite_eq_right d, h.little (by omega),
      Nat.add_assoc, ih, ih]
    split <;> rfl

theorem after_same (h : Within b c p len) {stop wide also count place : Nat} (hs : stop ≤ len) :
    Spec.Hii.after b (p + stop) wide also count (p + place) =
      (Spec.Hii.after c stop wide also count place).map (p + ·) := by
  unfold Spec.Hii.after
  rw [Nat.add_sub_add_left]
  exact texts_same h hs

/-- A head whose texts would start after the end is of no block. -/
theorem block_short {b : Bytes} {stop place : Nat} (two : 2 ≤ (Spec.Hii.head b stop place).kind)
    (h : stop < (Spec.Hii.head b stop place).start) : Spec.Hii.block b stop place = wrong := by
  have sa := head_sane b two
  rw [block_eq, ite_eq_right (by omega)]
  generalize Spec.Hii.head b stop place = g at sa h
  split
  next => rfl
  next e he =>
    have te := texts_some he
    have wi := sa.within
    have lo := sa.low
    refine ite_eq_left ?_
    by_cases z : g.many = 0
    · have := te.2.1 z
      split <;> omega
    · have := te.2.2 z
      omega

/-- The head `x` of a block says in its list what `y` says in the package. -/
structure Moved (p : Nat) (x y : Block) : Prop where
  /-- The numbers are the same. -/
  same : x.kind = y.kind ∧ x.font = y.font ∧ x.count = y.count ∧ x.many = y.many ∧ x.wide = y.wide
  /-- The places are moved. -/
  places : 2 ≤ y.kind → x.start = p + y.start ∧ (y.kind = 2 ∨ x.next = p + y.next) ∧
    (y.many = 0 ∨ x.limit = p + y.limit)

/-- Two heads say the same, or neither is of a block that can be read. -/
def Alike (p : Nat) (b c : Bytes) (stop place : Nat) : Prop :=
  Moved p (Spec.Hii.head b (p + stop) (p + place)) (Spec.Hii.head c stop place) ∨
    Spec.Hii.block b (p + stop) (p + place) = wrong ∧ Spec.Hii.block c stop place = wrong

theorem alike_short {stop place : Nat} {x y : Block} (hx : Spec.Hii.head b (p + stop) (p + place) = x)
    (hy : Spec.Hii.head c stop place = y) (kx : 2 ≤ x.kind) (ky : 2 ≤ y.kind) (sx : p + stop < x.start)
    (sy : stop < y.start) : Alike p b c stop place :=
  .inr ⟨block_short (by rw [hx]; exact kx) (by rw [hx]; exact sx),
    block_short (by rw [hy]; exact ky) (by rw [hy]; exact sy)⟩

theorem moved_textual {stop wide font count start start' : Nat} (e : start' = p + start) :
    Moved p (Spec.Hii.textual (p + stop) wide font count start') (Spec.Hii.textual stop wide font count start) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨e, .inl rfl, .inr rfl⟩⟩

theorem extended_alike (h : Within b c p len) {stop place head length length' : Nat} (hs : stop ≤ len)
    (h3 : 3 ≤ head) (hl : place + head ≤ stop → length' = length)
    (hx : Spec.Hii.head b (p + stop) (p + place) = Spec.Hii.extended b (p + stop) (p + place) head length')
    (hy : Spec.Hii.head c stop place = Spec.Hii.extended c stop place head length) :
    Alike p b c stop place := by
  by_cases r : place + head ≤ stop
  case neg =>
    have x0 : Spec.Hii.extended b (p + stop) (p + place) head length' = wrong := ite_eq_left (by omega)
    have y0 : Spec.Hii.extended c stop place head length = wrong := ite_eq_left (by omega)
    rw [x0] at hx
    rw [y0] at hy
    refine .inl ?_
    rw [hx, hy]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => absurd g (by decide)⟩
  rw [hl r] at hx
  unfold Spec.Hii.extended at hx hy
  rw [Nat.add_assoc p place 1, h.little (by omega)] at hx
  by_cases d : length < head ∨ stop < place + length
  · rw [ite_eq_left (by omega)] at hx
    rw [ite_eq_left d] at hy
    refine .inl ?_
    rw [hx, hy]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => absurd g (by decide)⟩
  rw [ite_eq_right (by omega)] at hx
  rw [ite_eq_right d] at hy
  by_cases f : c.little (place + 1) 1 = 0x40
  case neg =>
    rw [ite_eq_right f] at hx hy
    refine .inl ?_
    rw [hx, hy]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨Nat.add_assoc .., .inr (Nat.add_assoc ..), .inl rfl⟩⟩
  rw [ite_eq_left f] at hx hy
  by_cases r' : place + head + 7 ≤ stop
  · rw [Nat.add_assoc p place head, h.little (by omega)] at hx
    refine .inl ?_
    rw [hx, hy]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨Nat.add_assoc .., .inr (Nat.add_assoc ..),
      .inr (Nat.add_assoc ..)⟩⟩
  · exact alike_short hx hy (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)

theorem head_alike (h : Within b c p len) {stop place : Nat} (hs : stop ≤ len) : Alike p b c stop place := by
  have hx : Spec.Hii.head b (p + stop) (p + place) = _ := rfl
  have hy : Spec.Hii.head c stop place = _ := rfl
  conv at hx => rhs; unfold Spec.Hii.head
  conv at hy => rhs; unfold Spec.Hii.head
  dsimp only at hx hy
  have none_ : ∀ {k : Nat} {x : Block}, k < 2 → x = { kind := k } →
      Spec.Hii.head b (p + stop) (p + place) = x → Spec.Hii.head c stop place = x → Alike p b c stop place := by
    intro k x lt e ex ey
    subst e
    refine .inl ?_
    rw [ex, ey]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => absurd g (by dsimp only; omega)⟩
  by_cases c0 : stop ≤ place
  · rw [ite_eq_left (by omega)] at hx
    rw [ite_eq_left c0] at hy
    exact none_ (by decide) rfl hx hy
  rw [ite_eq_right (by omega), h.little (by omega)] at hx
  rw [ite_eq_right c0] at hy
  generalize c.little place 1 = sort at hx hy
  simp only [Nat.add_assoc] at hx
  have b1 : place + 2 ≤ stop → b.little (p + (place + 1)) 1 = c.little (place + 1) 1 := fun g => h.little (by omega)
  have b2 : place + 3 ≤ stop → b.little (p + (place + 2)) 1 = c.little (place + 2) 1 := fun g => h.little (by omega)
  have h1 : place + 3 ≤ stop → b.little (p + (place + 1)) 2 = c.little (place + 1) 2 := fun g => h.little (by omega)
  have h2 : place + 4 ≤ stop → b.little (p + (place + 2)) 2 = c.little (place + 2) 2 := fun g => h.little (by omega)
  have l2 : place + 6 ≤ stop → b.little (p + (place + 2)) 4 = c.little (place + 2) 4 := fun g => h.little (by omega)
  by_cases c1 : sort = 0
  · rw [ite_eq_left c1] at hx hy
    exact none_ (by decide) rfl hx hy
  rw [ite_eq_right c1] at hx hy
  by_cases c2 : 0x10 ≤ sort ∧ sort < 0x18
  · rw [ite_eq_left c2] at hx hy
    generalize (if sort < 0x14 then 1 else 2) = wide at hx hy
    by_cases d0 : sort % 4 = 0
    · rw [ite_eq_left d0] at hx hy
      refine .inl ?_
      rw [hx, hy]; exact moved_textual rfl
    rw [ite_eq_right d0] at hx hy
    by_cases d1 : sort % 4 = 1
    · rw [ite_eq_left d1] at hx hy
      by_cases r : place + 2 ≤ stop
      · rw [b1 r] at hx
        refine .inl ?_
        rw [hx, hy]; exact moved_textual rfl
      · exact alike_short hx hy (Nat.le_refl 2) (Nat.le_refl 2) (by unfold Spec.Hii.textual; dsimp only; omega)
          (by unfold Spec.Hii.textual; dsimp only; omega)
    rw [ite_eq_right d1] at hx hy
    by_cases d2 : sort % 4 = 2
    · rw [ite_eq_left d2] at hx hy
      by_cases r : place + 3 ≤ stop
      · rw [h1 r] at hx
        refine .inl ?_
        rw [hx, hy]; exact moved_textual rfl
      · exact alike_short hx hy (Nat.le_refl 2) (Nat.le_refl 2) (by unfold Spec.Hii.textual; dsimp only; omega)
          (by unfold Spec.Hii.textual; dsimp only; omega)
    rw [ite_eq_right d2] at hx hy
    by_cases r : place + 4 ≤ stop
    · rw [b1 (by omega), h2 r] at hx
      refine .inl ?_
      rw [hx, hy]; exact moved_textual rfl
    · exact alike_short hx hy (Nat.le_refl 2) (Nat.le_refl 2) (by unfold Spec.Hii.textual; dsimp only; omega)
        (by unfold Spec.Hii.textual; dsimp only; omega)
  rw [ite_eq_right c2] at hx hy
  have gap : ∀ {k more f f' g g' : Nat}, 2 ≤ k → (place + more ≤ stop → g' = g) →
      Spec.Hii.head b (p + stop) (p + place) =
        { kind := k, from_ := f', count := g', next := p + (place + more), start := p + (place + more) } →
      Spec.Hii.head c stop place =
        { kind := k, from_ := f, count := g, next := place + more, start := place + more } →
      Alike p b c stop place := by
    intro k more f f' g g' hk e ex ey
    by_cases r : place + more ≤ stop
    · rw [e r] at ex
      refine .inl ?_
      rw [ex, ey]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, .inr rfl, .inl rfl⟩⟩
    · exact alike_short ex ey hk hk (by dsimp only; omega) (by dsimp only; omega)
  by_cases c3 : sort = 0x20
  · rw [ite_eq_left c3] at hx hy
    exact gap (by decide) (fun _ => rfl) hx hy
  rw [ite_eq_right c3] at hx hy
  by_cases c4 : sort = 0x21
  · rw [ite_eq_left c4] at hx hy
    exact gap (by decide) h1 hx hy
  rw [ite_eq_right c4] at hx hy
  by_cases c5 : sort = 0x22
  · rw [ite_eq_left c5] at hx hy
    exact gap (by decide) b1 hx hy
  rw [ite_eq_right c5] at hx hy
  by_cases c6 : sort = 0x30
  · rw [ite_eq_left c6] at hx hy
    exact extended_alike h hs (by decide) b2 hx hy
  rw [ite_eq_right c6] at hx hy
  by_cases c7 : sort = 0x31
  · rw [ite_eq_left c7] at hx hy
    exact extended_alike h hs (by decide) h2 hx hy
  rw [ite_eq_right c7] at hx hy
  by_cases c8 : sort = 0x32
  · rw [ite_eq_left c8] at hx hy
    exact extended_alike h hs (by decide) l2 hx hy
  rw [ite_eq_right c8] at hx hy
  exact none_ (by decide) rfl hx hy

/-- A block is the same but for where the next one starts. -/
theorem block_same (h : Within b c p len) {stop place : Nat} (hs : stop ≤ len) :
    let x := Spec.Hii.block b (p + stop) (p + place)
    let y := Spec.Hii.block c stop place
    x.kind = y.kind ∧ x.font = y.font ∧ x.count = y.count ∧ (2 ≤ y.kind → x.next = p + y.next) := by
  dsimp only
  rcases head_alike h (place := place) hs with ⟨⟨k, f, n, m, w⟩, pl⟩ | ⟨e1, e2⟩
  case inr => rw [e1, e2]; exact ⟨rfl, rfl, rfl, fun g => absurd g (by decide)⟩
  have sa := @head_sane c stop place
  rw [block_eq, block_eq]
  generalize Spec.Hii.head b (p + stop) (p + place) = x at k f n m w pl
  generalize Spec.Hii.head c stop place = y at k f n m w pl sa
  by_cases lt : y.kind < 2
  · rw [ite_eq_left (by omega), ite_eq_left lt]
    exact ⟨k, f, n, fun g => by omega⟩
  rw [ite_eq_right (by omega), ite_eq_right lt]
  obtain ⟨p1, p2, p3⟩ := pl (by omega)
  have sa := sa (by omega)
  have e : Spec.Hii.after b x.limit x.wide 0 x.many x.start =
      (Spec.Hii.after c y.limit y.wide 0 y.many y.start).map (p + ·) := by
    rw [m, w, p1]
    rcases p3 with z | l
    · rw [z]; rfl
    · rw [l]; exact after_same h (by have := sa.low; omega)
  rw [e]
  cases Spec.Hii.after c y.limit y.wide 0 y.many y.start with
  | none => exact ⟨rfl, rfl, rfl, fun g => absurd (show 2 ≤ 0 from g) (by decide)⟩
  | some e =>
    dsimp only [Option.map_some]
    rw [show (if x.kind = 2 then p + e else x.next) = p + (if y.kind = 2 then e else y.next) by
      rw [k]
      by_cases g : y.kind = 2
      · rw [ite_eq_left g, ite_eq_left g]
      · rw [ite_eq_right g, ite_eq_right g]; exact p2.resolve_left g]
    generalize (if y.kind = 2 then e else y.next) = nx
    by_cases g : stop < nx
    · rw [ite_eq_left (by omega), ite_eq_left g]; exact ⟨rfl, rfl, rfl, fun g => absurd g (by decide)⟩
    · rw [ite_eq_right (by omega), ite_eq_right g]; exact ⟨k, f, n, fun _ => rfl⟩

/-- So a walk to the end goes the same way. -/
theorem walk_same (h : Within b c p len) {stop : Nat} (hs : stop ≤ len) : ∀ {turns place first top : Nat},
    (walk b (p + stop) 0 0 turns (p + place) first top).kind = 1 →
      (walk c stop 0 0 turns place first top).kind = 1 := by
  intro turns
  induction turns with
  | zero => intro place first top g; cases g
  | succ turns ih =>
    intro place first top g
    obtain ⟨k, f, n, nx⟩ := block_same h (place := place) hs
    rw [walk_succ, k, f, n] at g
    rw [walk_succ]
    split at g
    next => cases g
    next c0 =>
    rw [ite_eq_right c0]
    split at g
    next c1 => rw [ite_eq_left c1]
    next c1 =>
    rw [ite_eq_right c1]
    split at g
    next => cases g
    next c2 =>
    rw [ite_eq_right c2]
    split at g
    next => cases g
    next c3 =>
      rw [ite_eq_right c3]
      rw [nx (by omega)] at g
      exact ih g

/-- A package of strings that can be read in its list can be read by itself. -/
theorem strings_same (h : Within b c p len) (hl : 12 ≤ len)
    (g : (Spec.Hii.strings b p (p + len)).isSome = true) : (Spec.Hii.strings c 0 len).isSome = true := by
  unfold Spec.Hii.strings at g ⊢
  have bl : Spec.Hii.blocks b p = p + Spec.Hii.blocks c 0 := by
    unfold Spec.Hii.blocks
    rw [h.little (by omega), Nat.zero_add]
  rw [bl] at g
  generalize Spec.Hii.blocks c 0 = o at g
  by_cases d : len < o
  · rw [ite_eq_left (by omega)] at g; cases g
  rw [ite_eq_right (by omega), after_same h (by omega), after_same h (by omega)] at g
  rw [ite_eq_right d, Nat.zero_add]
  cases e1 : Spec.Hii.after c o 1 0 1 46 with
  | none => rw [e1] at g; cases g
  | some l =>
  cases e2 : Spec.Hii.after c o 1 59 1 46 with
  | none => rw [e1, e2] at g; cases g
  | some f =>
  rw [e1, e2] at g
  dsimp only [Option.map_some] at g ⊢
  unfold Spec.Hii.go at g ⊢
  rw [Nat.add_sub_add_left] at g
  split at g
  next k => rw [ite_eq_left (walk_same h (Nat.le_refl _) k)]; rfl
  next => cases g

/-! ## Keyboard layouts -/

theorem layout_same (h : Within b c p len) {place : Nat} :
    Spec.Hii.layout b (p + len) (p + place) = (Spec.Hii.layout c len place).map (p + ·) := by
  unfold Spec.Hii.layout
  by_cases d : len < place + 2
  · rw [ite_eq_left (.inl (by omega)), ite_eq_left (.inl d)]; rfl
  rw [h.little (by omega)]
  by_cases g : len < place + 2 ∨ c.little place 2 < 23 ∨ len < place + c.little place 2
  · rw [ite_eq_left (by omega), ite_eq_left g]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right g, Nat.add_assoc]; rfl

theorem layouts_same (h : Within b c p len) : ∀ {count place : Nat},
    layouts b (p + len) count (p + place) = layouts c len count place := by
  intro count
  induction count with
  | zero => intros; rfl
  | succ count ih =>
    intro place
    rw [layouts_succ, layouts_succ, layout_same h]
    cases Spec.Hii.layout c len place with
    | none => rfl
    | some next => exact ih

end LeanBoot.Core.Hii
