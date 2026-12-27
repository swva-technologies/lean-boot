-- SPDX-License-Identifier: MIT
import LeanBoot.Mapping.Refinement.Calls
import LeanBoot.Mapping.Refinement.History
import LeanBoot.Mapping.Refinement.Walk

/-!
# Page mapping: all the linked calls, one after another

`Holding` is what holds after any calls. Each call is followed by what is left to its caller,
`carry`.
-/

namespace LeanBoot.Core.Mapping

open LeanBoot.Mapping LeanBoot.Spec.Mapping
open Mem (word put)

variable {w : UInt64} {m m' : Mem w} {base : Nat} {s : State}

/-! ## The start -/

/-- What the first call is given about the firmware. -/
structure Parts where
  /-- The address of the words. -/
  base : UInt64
  /-- The first page of the code. -/
  code : UInt64
  /-- The first page of the constants. -/
  constants : UInt64
  /-- The first page of the data. -/
  data : UInt64
  /-- The guard page. -/
  guard : UInt64
  /-- The first page after it. -/
  stack : UInt64
  /-- The first page after the firmware. -/
  last : UInt64

/-- The same as numbers. -/
def Parts.layout (a : Parts) : Layout :=
  ⟨a.code.toNat, a.constants.toNat, a.data.toNat, a.guard.toNat, a.stack.toNat, a.last.toNat⟩

/-- The linked call `lean_boot_mapping_start`. -/
def Parts.begin (a : Parts) (m : Mem w) : Mem w :=
  start w a.base a.code a.constants a.data a.guard a.stack a.last m

/-- What holds after any calls. -/
def Holding (m : Mem w) (base : Nat) (s : State) (h : List (Ask × Answer)) : Prop :=
  Inv m base s ∧ Past h s

theorem start_did (hw : 2048 ≤ w.toNat) (a : Parts) (m : Mem w) :
    Holding (a.begin m) a.base.toNat (fresh a.base.toNat a.layout) [] ∧
      (a.begin m).read 0 = 0 ∧ (a.begin m).rounds = m.rounds + 512 := by
  have r1 : 0 < room w := by unfold room; rw [ite_eq_right (by omega)]; omega
  unfold Parts.begin start
  dsimp only
  have good : (a.code < a.constants && a.constants ≤ a.data && a.data ≤ a.guard &&
      a.guard ≤ a.stack && a.stack ≤ a.last && a.last ≤ 134217728 && a.base % 4096 == 0 &&
      a.base ≤ 274877906944) = (a.layout.good && a.base.toNat % 4096 = 0 && a.base.toNat ≤ 2 ^ 38) := by
    rw [Bool.eq_iff_iff]
    unfold Layout.good Parts.layout limit
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt,
      UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod]
  rw [good]
  generalize hm : put (put (put (put (put (put (put (put _ 4 _) 5 _) 6 _) 7 _) 8 _) 9 _) 10 _) 11 _ = m1
  have rm : m1.rounds = m.rounds := by rw [← hm]; rfl
  have low : ∀ j, j < 12 → m1.read j = if j = 11 then a.last else if j = 10 then a.stack
      else if j = 9 then a.guard else if j = 8 then a.data else if j = 7 then a.constants
      else if j = 6 then a.code else if j = 5 then 0 else if j = 4 then
        (if a.layout.good && a.base.toNat % 4096 = 0 && a.base.toNat ≤ 2 ^ 38 then 0 else 3)
      else if j = 3 then 1 else if j = 2 then 1 else if j = 1 then a.base else 0 := by
    intro j hj
    rw [← hm]
    simp only [Mem.read_put]
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
      j = 10 ∨ j = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  clear hm
  have h0 : (0 : UInt64) < slots w := slots_lt.mpr r1
  obtain ⟨la, lr⟩ := lay_did (m := m1) (t := 0) r1 0 262144 0
  generalize lay m1 0 0 262144 0 = m2 at la lr ⊢
  rw [dite_eq_left h0]
  generalize hm : Rows.write m2 0 0 262144 0 0 _ = m3
  have rd : ∀ j, j < 32 ∨ 36 ≤ j → m3.read j = m2.read j := fun j h => by
    rw [← hm, Rows.write_read]
    simp only [nat0]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have row : m3.read 32 = 0 ∧ m3.read 33 = 262144 := by
    rw [← hm, Rows.write_read, Rows.write_read]
    exact ⟨ite_eq_left rfl, (ite_eq_right (by decide)).trans (ite_eq_left rfl)⟩
  have rr : m3.rounds = m2.rounds := by rw [← hm]; rfl
  clear hm
  have lo : ∀ j, j < 12 → m3.read j = m1.read j := fun j h => by
    rw [rd j (.inl (by omega)), la, ite_eq_right (by simp only [nat0]; omega)]
  have zero : ∀ i < 512, cellAt m3 0 i = 0 := fun i hi => by
    unfold cellAt
    rw [rd _ (by omega), la, ite_eq_left (by simp only [nat0]; omega)]
    exact ite_eq_left rfl
  have p := past_fresh a.base.toNat a.layout
  refine ⟨⟨{ told := ?_, good := p.good, tables := ?_, find := ?_ }, p⟩,
    (lo 0 (by decide)).trans (low 0 (by decide)), by rw [rr, lr, rm]⟩
  · exact {
      place := by rw [lo 1 (by decide), low 1 (by decide)]; rfl
      stage := by
        rw [lo 4 (by decide), low 4 (by decide)]
        unfold fresh
        show (if (a.layout.good && a.base.toNat % 4096 = 0 && a.base.toNat ≤ 2 ^ 38) = true
          then (0 : UInt64) else 3) = stageNum (if _ then _ else _)
        split <;> rfl
      count := by rw [lo 5 (by decide), low 5 (by decide)]; rfl
      fits := Nat.zero_le _
      ram := nofun
      parts := by
        rw [lo 6 (by decide), lo 7 (by decide), lo 8 (by decide), lo 9 (by decide),
          lo 10 (by decide), lo 11 (by decide), low 6 (by decide), low 7 (by decide),
          low 8 (by decide), low 9 (by decide), low 10 (by decide), low 11 (by decide)]
        rfl }
  · have one : ∀ (t : Nat) (r : Nat × Nat), (whole [])[t]? = some r → t = 0 ∧ r = (0, 2 ^ 18) :=
      fun t r h => by
        have : t < 1 := get_lt h
        have : t = 0 := by omega
        subst this
        exact ⟨rfl, (Option.some.inj h).symm⟩
    exact {
      count := by rw [lo 2 (by decide), low 2 (by decide)]; rfl
      fits := r1
      root := rfl
      rows := fun t r h => by
        obtain ⟨rfl, rfl⟩ := one t r h
        unfold rowOf
        rw [row.1, row.2]; rfl
      leaves := fun t r h i hi _ => by
        obtain ⟨rfl, rfl⟩ := one t r h
        rw [zero i hi]; exact (entry_nothing _ _).symm
      links := fun t r h i hi _ u hu => by
        obtain ⟨rfl, rfl⟩ := one t r h
        have := congrArg Prod.snd (one u _ hu).2
        exact absurd (show 2 ^ 18 / 512 = 2 ^ 18 from this) (by decide) }
  · intro h
    have c : (fresh a.base.toNat a.layout).stage ≠ .closed := h.resolve_right fun h => h rfl
    unfold fresh at c
    dsimp only at c
    split at c
    next g =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at g
      exact ⟨by rw [lo 1 (by decide), low 1 (by decide)]; rfl, g.1.2, g.2⟩
    · exact absurd rfl c

/-! ## Joining the new tables -/

/-- A change of words that asks no more than a plain store of the processor. -/
def Soft (m m' : Mem w) (base : Nat) : Prop :=
  ∀ a < 2 ^ 39, ∀ place ∈ placesFrom (memoryOf base m) a 2 (base + 12288),
    Gentle (memoryOf base m place) (memoryOf base m' place)

theorem places_cells (i : Inv m base s) {a : Nat} (ha : a < 2 ^ 39) {place : Nat}
    (hp : place ∈ placesFrom (memoryOf base m) a 2 (base + 12288)) :
    ∃ v r j, (whole s.regions)[v]? = some r ∧ j < 512 ∧ place = placeOf base v j :=
  (walk_did i.tables i.find.many i.good.shaped i.good.even (Nat.le_refl _) (level := 2) (u := 0)
    i.tables.root rfl (Nat.zero_le _) (by dsimp only; omega)).2 place hp

theorem Did.joined {x : State × Answer} {n : Nat} (d : Did m m' base s x n) :
    Inv (carry m') base x.1 := by
  obtain ⟨t, j⟩ := carry_did d.tables d.good.shaped (Nat.succ_pos _) d.more d.old
  have k : ∀ i, Other i → (carry m').read i = m'.read i := fun i o =>
    j.low i (by unfold Other at o; omega)
  exact ⟨d.told.keep fun i o _ => k i o, d.good, t, fun h => (d.find h).keep k⟩

theorem Did.soft {x : State × Answer} {n : Nat} (i : Inv m base s) (d : Did m m' base s x n) :
    Soft m m' base := by
  intro a ha place hp
  obtain ⟨v, r, j, hv, hj, rfl⟩ := places_cells i ha hp
  rw [memory_cell, memory_cell]
  rcases d.cells v r hv j hj with e | ⟨ne, b, e, mild⟩
  · exact .inl e.symm
  · obtain ⟨z0, z1⟩ := i.good.shaped.sizes (get_mem hv)
    have pg := (i.good.shaped.page_lt (get_mem hv) hj).1
    rcases i.tables.reads i.find.many i.good.shaped (Nat.le_refl _) hv hj with
      ⟨-, e', -⟩ | ⟨u, n1, -, -, -, y, -⟩
    · rw [e, e']; exact entry_gentle (by omega) (by omega) mild
    · exact absurd y (ne.resolve_left n1)

theorem Ready.joined {n : Nat} (i : Inv m base s) (r : Ready m m' base s s n) :
    Inv (carry m') base s := by
  have c : (m'.read 3).toNat = (m'.read 2).toNat := by rw [r.old, r.words 2 (.inl rfl)]
  have e : carry m' = m' := by unfold carry; rw [c, Nat.sub_self]; rfl
  rw [e]
  exact ⟨r.told, i.good, r.tables i, r.find i⟩

theorem Ready.soft {n : Nat} (i : Inv m base s) (r : Ready m m' base s s n) : Soft m m' base := by
  intro a ha place hp
  obtain ⟨v, r', j, hv, hj, rfl⟩ := places_cells i ha hp
  rw [memory_cell, memory_cell]
  exact .inl (r.words _ (by omega)).symm

/-! ## The calls -/

/-- One of the eight linked calls that come after the first, in the words it is given. -/
inductive Act where
  /-- `lean_boot_mapping_ram`. -/
  | ram (start length : UInt64)
  /-- `lean_boot_mapping_hide`. -/
  | hide (start length : UInt64)
  /-- `lean_boot_mapping_place`. -/
  | place (start length : UInt64)
  /-- `lean_boot_mapping_device`. -/
  | device (start length least align : UInt64)
  /-- `lean_boot_mapping_divide`. -/
  | divide (start pages : UInt64)
  /-- `lean_boot_mapping_permit`. -/
  | permit (start pages : UInt64) (use : Use)
  /-- `lean_boot_mapping_apart`. -/
  | apart (start length least align : UInt64)
  /-- `lean_boot_mapping_usable`. -/
  | usable (start length : UInt64) (need : Need)

/-- What the linked call leaves in the words. -/
def Act.run (m : Mem w) : Act → Mem w
  | .ram a n => Mapping.ram w a n m
  | .hide a n => Mapping.hide w a n m
  | .place a n => Mapping.place w a n m
  | .device a n least align => Mapping.device w a n least align m
  | .divide a n => Mapping.divide w a n m
  | .permit a n use => Mapping.permit w a n (num (access use)) m
  | .apart a n least align => Mapping.apart w a n least align m
  | .usable a n need => Mapping.usable w a n (needNum need) m

/-- What it asks for, if it is not a question. -/
def Act.ask : Act → Option Ask
  | .ram a n => some (.ram a.toNat n.toNat)
  | .hide a n => some (.hide a.toNat n.toNat)
  | .place a n => some (.place a.toNat n.toNat)
  | .device a n least align => some (.device a.toNat n.toNat least.toNat align.toNat)
  | .divide a n => some (.divide a.toNat n.toNat)
  | .permit a n use => some (.permit a.toNat n.toNat use)
  | .apart .. | .usable .. => none

/-- The answer to a question. -/
def Act.answer (s : State) : Act → Bool
  | .apart a n least align => s.apart a.toNat n.toNat least.toNat align.toNat
  | .usable a n need => s.usable a.toNat n.toNat need
  | _ => false

/-- The state after a call. -/
def Act.next (room : Nat) (s : State) (a : Act) : State :=
  match a.ask with
  | some ask => (step room s ask).1
  | none => s

/-- What the caller reads: the number of the answer, or whether it is yes. -/
noncomputable def Act.reads (m : Mem w) (a : Act) : UInt64 ⊕ Bool :=
  if a.ask.isSome then .inl (m.read 0) else .inr (m.read 0 = 0)

/-- What it should read. -/
def Act.right (room : Nat) (s : State) (a : Act) : UInt64 ⊕ Bool :=
  match a.ask with
  | some ask => .inl (answerNum (step room s ask).2)
  | none => .inr (a.answer s)

/-- What every linked call does. -/
structure Acted (m : Mem w) (base : Nat) (s : State) (h : List (Ask × Answer)) (a : Act) : Prop where
  /-- The words say so, once the new tables are joined. -/
  holding : Holding (carry (a.run m)) base (a.next (room w) s)
    (match a.ask with
      | some ask => (ask, (step (room w) s ask).2) :: h
      | none => h)
  /-- The answer is right. -/
  reads : a.reads (a.run m) = a.right (room w) s
  /-- The core only makes changes that need no care. -/
  soft : Soft m (a.run m) base
  /-- How many rounds it took. -/
  rounds : (a.run m).rounds ≤ m.rounds + 647722

theorem Did.acted {h : List (Ask × Answer)} {a : Act} {ask : Ask} {n : Nat} (e : a.ask = some ask)
    (i : Inv m base s) (p : Past h s) (d : Did m (a.run m) base s (step (room w) s ask) n)
    (hn : n ≤ 647722) : Acted m base s h a where
  holding := by unfold Act.next; rw [e]; exact ⟨d.joined, past_step p ask d.good⟩
  reads := by unfold Act.reads Act.right; rw [e]; exact congrArg _ d.status
  soft := d.soft i
  rounds := by have := d.rounds; omega

theorem Asked.acted {h : List (Ask × Answer)} {a : Act} {n : Nat} (e : a.ask = none)
    (i : Inv m base s) (p : Past h s) (d : Asked m (a.run m) base s (a.answer s) n)
    (hn : n ≤ 647722) : Acted m base s h a where
  holding := by unfold Act.next; rw [e]; exact ⟨d.ready.joined i, p⟩
  reads := by
    unfold Act.reads Act.right; rw [e]
    refine congrArg Sum.inr ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact d.status
  soft := d.ready.soft i
  rounds := by have := d.ready.rounds; omega

theorem Act.did {h : List (Ask × Answer)} (k : Holding m base s h) (a : Act) :
    Acted m base s h a := by
  obtain ⟨i, p⟩ := k
  cases a with
  | ram a n => exact (ram_did i p.toSafe a n).acted rfl i p (by omega)
  | hide a n => exact (hide_did i a n).acted rfl i p (by omega)
  | place a n => exact (place_did i a n).acted rfl i p (by omega)
  | device a n least align => exact (device_did i p.toSafe a n least align).acted rfl i p (by omega)
  | divide a n => exact (divide_did i a n).acted rfl i p (by omega)
  | permit a n use => exact (permit_did i a n use).acted rfl i p (by omega)
  | apart a n least align => exact (apart_did i a n least align).acted rfl i p (by omega)
  | usable a n need => exact (usable_did i a n need).acted rfl i p (by omega)

/-- What the processor finds, once the new tables are joined. -/
theorem Holding.finds {h : List (Ask × Answer)} (k : Holding m base s h) (a : Nat) :
    walk (memoryOf base m) (base + 12288) a = (s.access (a / 4096)).shown a :=
  finds_did k.1.tables k.1.find.many k.1.good.shaped k.1.good.even (Nat.le_refl _) k.1.good.high a

end LeanBoot.Core.Mapping
