-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Hii.Texts

/-!
# Blocks of strings: reading one
-/

namespace LeanBoot.Core.Hii

open Mem (word put)
open LeanBoot.Spec.Hii (Block wrong)

variable {n w : UInt64} {m : Mem w}

/-- The words that hold a block say what the specification says. -/
structure Holds (m : Mem w) (c : Block) : Prop where
  /-- The kind is always there. -/
  kind : (m.read 11).toNat = c.kind
  /-- The rest is there if there is a block. -/
  rest : 2 ≤ c.kind → (m.read 12).toNat = c.font ∧ (m.read 13).toNat = c.from_ ∧
    (m.read 14).toNat = c.count ∧ (m.read 15).toNat = c.next ∧ (m.read 16).toNat = c.many ∧
    (m.read 17).toNat = c.start ∧ (m.read 18).toNat = c.limit ∧ (m.read 19).toNat = c.wide

/-- What a head leaves. -/
structure Headed (m m' : Mem w) (c : Block) : Prop where
  /-- It writes nothing but the block. -/
  keeps : ∀ j, j < 11 ∨ 19 < j → m'.read j = m.read j
  /-- It has no loop. -/
  rounds : m'.rounds = m.rounds
  /-- The block. -/
  holds : Holds m' c

theorem headed_kind {k : UInt64} {c : Block} (h : k.toNat = c.kind) (lt : c.kind < 2) :
    Headed m (put m 11 k) c := by
  refine ⟨fun j hj => ?_, rfl, ?_, fun g => absurd g (by omega)⟩
  · rw [Mem.read_put]; exact ite_eq_right (by rintro rfl; simp at hj)
  · rw [Mem.read_put]; exact (congrArg UInt64.toNat (ite_eq_left rfl)).trans h

theorem headed_leave {kind font from_ count next many start limit wide : UInt64} {c : Block}
    (h1 : kind.toNat = c.kind) (h2 : font.toNat = c.font) (h3 : from_.toNat = c.from_)
    (h4 : count.toNat = c.count) (h5 : next.toNat = c.next) (h6 : many.toNat = c.many)
    (h7 : start.toNat = c.start) (h8 : limit.toNat = c.limit) (h9 : wide.toNat = c.wide) :
    Headed m (leave m kind font from_ count next many start limit wide) c := by
  unfold leave
  refine ⟨fun j hj => ?_, rfl, ?_, fun _ => ?_⟩
  · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    repeat rw [ite_eq_right (by omega)]
  · simpa only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff,
      reduceIte] using h1
  · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
    exact ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem headed_extended (t : Input n) {stop place head length : UInt64} (hp : place.toNat < 2 ^ 33)
    (hh : head.toNat < 8) (hl : length.toNat < 2 ^ 32) :
    Headed m (extended t stop place head length m)
      (Spec.Hii.extended t.view stop.toNat place.toNat head.toNat length.toNat) := by
  unfold extended Spec.Hii.extended
  have pl : (place + length).toNat = place.toNat + length.toNat := plus (by omega)
  have p1 : (place + 1).toNat = place.toNat + 1 := plus (by rw [UInt64.toNat_one]; omega)
  have ph : (place + head).toNat = place.toNat + head.toNat := plus (by omega)
  have c1 : (length < head ∨ stop < place + length) ↔
      (length.toNat < head.toNat ∨ stop.toNat < place.toNat + length.toNat) := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, pl]
  by_cases d : length.toNat < head.toNat ∨ stop.toNat < place.toNat + length.toNat
  · rw [ite_eq_left (c1.mpr d), ite_eq_left d]
    exact headed_kind rfl (by decide)
  · rw [ite_eq_right (mt c1.mp d), ite_eq_right d]
    have c2 : t.at (place + 1) = 0x40 ↔ t.view.little (place.toNat + 1) 1 = 0x40 := by
      rw [eq_nat, at_little, p1]; exact Iff.rfl
    by_cases e : t.view.little (place.toNat + 1) 1 = 0x40
    · rw [ite_eq_left (c2.mpr e), ite_eq_left e]
      refine headed_leave rfl (by rw [at_little, ph]) ?_ rfl pl rfl ?_ pl rfl
      · rw [plus (by rw [ph, UInt64.toNat_one]; omega), ph]; rfl
      · rw [plus (by rw [ph]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega), ph]; rfl
    · rw [ite_eq_right (mt c2.mp e), ite_eq_right e]
      exact headed_leave rfl rfl rfl rfl pl rfl pl rfl rfl

theorem headed_textual {stop wide font count start : UInt64} {k1 k2 k3 k4 : Nat}
    (h1 : wide.toNat = k1) (h2 : font.toNat = k2) (h3 : count.toNat = k3) (h4 : start.toNat = k4) :
    Headed m (textual stop wide font count start m) (Spec.Hii.textual stop.toNat k1 k2 k3 k4) :=
  headed_leave rfl h2 h4 h3 rfl h3 h4 rfl h1

theorem head_did (t : Input n) {stop place : UInt64} (hp : place.toNat < 2 ^ 33) :
    Headed m (head t stop place m) (Spec.Hii.head t.view stop.toNat place.toNat) := by
  have small : ∀ k : UInt64, k.toNat < 8 → (place + k).toNat = place.toNat + k.toNat :=
    fun k h => plus (by omega)
  have p1 := small 1 (by decide)
  have p2 := small 2 (by decide)
  have p3 := small 3 (by decide)
  have p4 := small 4 (by decide)
  have s0 := at_little t place
  have b1 : (t.at (place + 1)).toNat = t.view.little (place.toNat + 1) 1 := by rw [at_little, p1]; rfl
  have b2 : (t.at (place + 2)).toNat = t.view.little (place.toNat + 2) 1 := by rw [at_little, p2]; rfl
  have h1 : (t.half (place + 1)).toNat = t.view.little (place.toNat + 1) 2 := by
    rw [half_eq t _ (by rw [p1, UInt64.toNat_one]; omega), p1]; rfl
  have h2 : (t.half (place + 2)).toNat = t.view.little (place.toNat + 2) 2 := by
    rw [half_eq t _ (by rw [p2]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega), p2]; rfl
  have l2 : (t.word (place + 2)).toNat = t.view.little (place.toNat + 2) 4 := by
    rw [word_eq t _ (by rw [p2]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega), p2]; rfl
  unfold head Spec.Hii.head
  dsimp only
  rw [← s0]
  generalize t.at place = sort
  have cp : stop ≤ place ↔ stop.toNat ≤ place.toNat := UInt64.le_iff_toNat_le
  have eqs : ∀ k : UInt64, sort = k ↔ sort.toNat = k.toNat := fun _ => eq_nat
  have mod : ∀ k : UInt64, sort % 4 = k ↔ sort.toNat % 4 = k.toNat := fun k => by
    rw [eq_nat, UInt64.toNat_mod]; exact Iff.rfl
  by_cases c0 : stop.toNat ≤ place.toNat
  · rw [ite_eq_left (cp.mpr c0), ite_eq_left c0]; exact headed_kind rfl (by decide)
  rw [ite_eq_right (mt cp.mp c0), ite_eq_right c0]
  by_cases c1 : sort.toNat = 0
  · rw [ite_eq_left ((eqs 0).mpr c1), ite_eq_left c1]; exact headed_kind rfl (by decide)
  rw [ite_eq_right (mt (eqs 0).mp c1), ite_eq_right c1]
  have ct : (0x10 ≤ sort ∧ sort < 0x18) ↔ (0x10 ≤ sort.toNat ∧ sort.toNat < 0x18) := by
    rw [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]; exact Iff.rfl
  by_cases c2 : 0x10 ≤ sort.toNat ∧ sort.toNat < 0x18
  · rw [ite_eq_left (ct.mpr c2), ite_eq_left c2]
    have wd : (if sort < 0x14 then 1 else 2 : UInt64).toNat = if sort.toNat < 0x14 then 1 else 2 := by
      have : sort < 0x14 ↔ sort.toNat < 0x14 := by rw [UInt64.lt_iff_toNat_lt]; exact Iff.rfl
      by_cases d : sort.toNat < 0x14
      · rw [ite_eq_left (this.mpr d), ite_eq_left d]; rfl
      · rw [ite_eq_right (mt this.mp d), ite_eq_right d]; rfl
    by_cases d0 : sort.toNat % 4 = 0
    · rw [ite_eq_left ((mod 0).mpr d0), ite_eq_left d0]; exact headed_textual wd rfl rfl p1
    rw [ite_eq_right (mt (mod 0).mp d0), ite_eq_right d0]
    by_cases d1 : sort.toNat % 4 = 1
    · rw [ite_eq_left ((mod 1).mpr d1), ite_eq_left d1]; exact headed_textual wd b1 rfl p2
    rw [ite_eq_right (mt (mod 1).mp d1), ite_eq_right d1]
    by_cases d2 : sort.toNat % 4 = 2
    · rw [ite_eq_left ((mod 2).mpr d2), ite_eq_left d2]; exact headed_textual wd rfl h1 p3
    rw [ite_eq_right (mt (mod 2).mp d2), ite_eq_right d2]
    exact headed_textual wd b1 h2 p4
  rw [ite_eq_right (mt ct.mp c2), ite_eq_right c2]
  by_cases c3 : sort.toNat = 0x20
  · rw [ite_eq_left ((eqs 0x20).mpr c3), ite_eq_left c3]
    exact headed_leave rfl rfl h1 rfl p3 rfl p3 rfl rfl
  rw [ite_eq_right (mt (eqs 0x20).mp c3), ite_eq_right c3]
  by_cases c4 : sort.toNat = 0x21
  · rw [ite_eq_left ((eqs 0x21).mpr c4), ite_eq_left c4]
    exact headed_leave rfl rfl rfl h1 p3 rfl p3 rfl rfl
  rw [ite_eq_right (mt (eqs 0x21).mp c4), ite_eq_right c4]
  by_cases c5 : sort.toNat = 0x22
  · rw [ite_eq_left ((eqs 0x22).mpr c5), ite_eq_left c5]
    exact headed_leave rfl rfl rfl b1 p2 rfl p2 rfl rfl
  rw [ite_eq_right (mt (eqs 0x22).mp c5), ite_eq_right c5]
  by_cases c6 : sort.toNat = 0x30
  · rw [ite_eq_left ((eqs 0x30).mpr c6), ite_eq_left c6, ← b2]
    exact headed_extended t hp (by decide) (by rw [b2]; have := little_lt t.view 1 (place.toNat + 2); omega)
  rw [ite_eq_right (mt (eqs 0x30).mp c6), ite_eq_right c6]
  by_cases c7 : sort.toNat = 0x31
  · rw [ite_eq_left ((eqs 0x31).mpr c7), ite_eq_left c7, ← h2]
    exact headed_extended t hp (by decide) (by rw [h2]; have := little_lt t.view 2 (place.toNat + 2); omega)
  rw [ite_eq_right (mt (eqs 0x31).mp c7), ite_eq_right c7]
  by_cases c8 : sort.toNat = 0x32
  · rw [ite_eq_left ((eqs 0x32).mpr c8), ite_eq_left c8, ← l2]
    exact headed_extended t hp (by decide) (by rw [l2]; have := little_lt t.view 4 (place.toNat + 2); omega)
  rw [ite_eq_right (mt (eqs 0x32).mp c8), ite_eq_right c8]
  exact headed_kind rfl (by decide)

/-! ## What is true of any head -/

/-- The parts of a block that is not wrong and not the end. -/
structure Sane (c : Block) (stop place : Nat) : Prop where
  /-- Its texts start after it does. -/
  starts : place < c.start ∧ c.start < place + 2 ^ 32 + 15
  /-- They end before what is read ends. -/
  limit : c.many ≠ 0 → c.limit ≤ stop
  /-- The place is no larger than that anyway. -/
  low : c.limit ≤ stop
  /-- A unit has one byte or two. -/
  wide : c.wide = 1 ∨ c.wide = 2
  /-- It has at most as many numbers as 16 bits can say. -/
  count : c.count < 65536
  /-- And as many texts. -/
  many : c.many < 65536
  /-- The number of a font is a byte. -/
  font : c.font < 256
  /-- The next block starts later. -/
  next : c.kind = 2 ∨ place < c.next ∧ c.next < place + 2 ^ 32
  /-- Its texts are not in the next block. -/
  within : c.kind = 2 ∨ c.many = 0 ∧ c.start ≤ c.next ∨ c.many = 1 ∧ c.limit = c.next
  /-- A block of texts has a number for each. -/
  each : c.kind = 2 → c.many = c.count ∧ c.start = c.from_ ∧ c.limit = stop
  /-- A number that another string is named by has 16 bits. -/
  same : c.kind = 3 → c.from_ < 65536
  /-- A font has its size and its style before its name. -/
  form : c.kind = 5 → c.start = c.from_ + 6 ∧ c.many = 1 ∧ c.wide = 2 ∧ c.limit ≤ stop ∧ c.count = 0 ∧
    place < c.from_
  /-- There is no other kind. -/
  kinds : c.kind ≤ 6

theorem extended_sane (b : Bytes) {stop place head length : Nat} (h0 : 0 < head) (hh : head ≤ 8)
    (hl : length < 2 ^ 32) (h : 2 ≤ (Spec.Hii.extended b stop place head length).kind) :
    Sane (Spec.Hii.extended b stop place head length) stop place := by
  unfold Spec.Hii.extended at h ⊢
  have := little_lt b 1 (place + head)
  split at h
  · exact absurd h (by decide)
  · rename_i c
    rw [ite_eq_right c]
    split
    all_goals constructor <;> (try dsimp only) <;> omega

theorem textual_sane {stop place wide font count start : Nat} (h1 : wide = 1 ∨ wide = 2) (h2 : font < 256)
    (h3 : count < 65536) (h4 : place < start ∧ start ≤ place + 15) :
    Sane (Spec.Hii.textual stop wide font count start) stop place := by
  unfold Spec.Hii.textual
  constructor <;> (try dsimp only) <;> omega

theorem head_sane (b : Bytes) {stop place : Nat} (h : 2 ≤ (Spec.Hii.head b stop place).kind) :
    Sane (Spec.Hii.head b stop place) stop place := by
  have b1 := little_lt b 1 (place + 1)
  have b2 := little_lt b 2 (place + 1)
  have b3 := little_lt b 2 (place + 2)
  have b4 := little_lt b 1 (place + 2)
  have b5 := little_lt b 4 (place + 2)
  have wd : ∀ s : Nat, (if s < 0x14 then 1 else 2) = 1 ∨ (if s < 0x14 then 1 else 2) = 2 := fun s => by
    split
    · exact .inl rfl
    · exact .inr rfl
  generalize hc : Spec.Hii.head b stop place = c at h
  unfold Spec.Hii.head at hc
  dsimp only at hc
  repeat' split at hc
  all_goals subst hc
  all_goals first
    | exact absurd h (by decide)
    | exact extended_sane b (by decide) (by decide) (by omega) h
    | exact textual_sane (by first | exact .inl rfl | exact .inr rfl | exact wd _) (by omega) (by omega) (by omega)
    | (constructor <;> (try dsimp only) <;> omega)

/-! ## A whole block -/

/-- What is true of a block that can be read. -/
structure Sound (c : Block) (stop place : Nat) : Prop where
  /-- It ends later than it starts, and before what is read ends. -/
  next : place < c.next ∧ c.next ≤ stop
  /-- All but that is as its head says. -/
  head : ∃ h : Block, Sane h stop place ∧ c = { h with next := c.next } ∧ (h.kind ≠ 2 → h.next = c.next)

theorem block_eq (b : Bytes) (stop place : Nat) : Spec.Hii.block b stop place =
    if (Spec.Hii.head b stop place).kind < 2 then Spec.Hii.head b stop place
    else match Spec.Hii.after b (Spec.Hii.head b stop place).limit (Spec.Hii.head b stop place).wide 0
        (Spec.Hii.head b stop place).many (Spec.Hii.head b stop place).start with
      | none => wrong
      | some e =>
        if stop < (if (Spec.Hii.head b stop place).kind = 2 then e else (Spec.Hii.head b stop place).next)
        then wrong
        else { Spec.Hii.head b stop place with
          next := if (Spec.Hii.head b stop place).kind = 2 then e else (Spec.Hii.head b stop place).next } := rfl

/-- What reading a block leaves. -/
structure Blocked (m m' : Mem w) (stop place : Nat) (c : Block) : Prop where
  /-- Words 11 to 21 are its own. -/
  keeps : ∀ j, j < 11 ∨ 21 < j → m'.read j = m.read j
  /-- The block. -/
  holds : Holds m' c
  /-- It makes no more rounds than the block has bytes. -/
  rounds : if c.kind < 2 then m'.rounds ≤ m.rounds + (stop - place) + 2
    else m'.rounds + place ≤ m.rounds + c.next
  /-- What a good one is like. -/
  sound : 2 ≤ c.kind → Sound c stop place

theorem holds_wrong : Holds (put m 11 0) wrong :=
  (headed_kind (m := m) (k := 0) (c := wrong) rfl (by decide)).holds

theorem block_did (t : Input n) {stop place : UInt64} (hs : stop.toNat < 2 ^ 33) (hp : place.toNat < 2 ^ 33) :
    Blocked m (block t stop place m) stop.toNat place.toNat
      (Spec.Hii.block t.view stop.toNat place.toNat) := by
  obtain ⟨k, rs, hd⟩ := head_did (m := m) t (stop := stop) hp
  have sane := head_sane t.view (stop := stop.toNat) (place := place.toNat)
  rw [block_eq]
  unfold block
  dsimp only
  generalize head t stop place m = m1 at k rs hd
  generalize Spec.Hii.head t.view stop.toNat place.toNat = h at hd sane
  have rw11 : ∀ i (hi : i.toNat < 32), word m1 i hi = m1.read i.toNat := fun i hi => Mem.word_eq ..
  simp only [rw11, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have c1 : m1.read 11 < 2 ↔ h.kind < 2 := by rw [UInt64.lt_iff_toNat_lt, hd.kind]; exact Iff.rfl
  by_cases d : h.kind < 2
  · rw [ite_eq_left (c1.mpr d), ite_eq_left d]
    exact ⟨fun j hj => k j (by omega), hd, by rw [ite_eq_left d]; omega, fun g => absurd g (by omega)⟩
  rw [ite_eq_right (mt c1.mp d), ite_eq_right d]
  have sane := sane (by omega)
  obtain ⟨r12, r13, r14, r15, r16, r17, r18, r19⟩ := hd.rest (by omega)
  have a1 := sane.starts
  have a2 := sane.limit
  have a3 := sane.next
  have a4 := sane.within
  have wd : m1.read 19 = 1 ∨ m1.read 19 = 2 := by
    rw [eq_nat, eq_nat (a := m1.read 19) (b := 2), r19]; exact sane.wide
  have lim : (m1.read 18).toNat < 2 ^ 35 := by rw [r18]; have := sane.low; omega
  obtain ⟨ak, ar⟩ := after_did (m := m1) t (also := 0) (count := m1.read 16) wd lim
    (place := m1.read 17) (by omega)
  rw [r16, r17, r18, r19, UInt64.toNat_zero] at ar
  generalize after t (m1.read 18) (m1.read 19) 0 (m1.read 16) (m1.read 17) m1 = m2 at ak ar
  unfold close
  dsimp only
  have rw2 : ∀ i (hi : i.toNat < 32), word m2 i hi = m2.read i.toNat := fun i hi => Mem.word_eq ..
  simp only [rw2, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [ak 11 (by decide) (by decide), ak 15 (by decide) (by decide)]
  have keeps : ∀ j, j < 11 ∨ 21 < j → m2.read j = m.read j := fun j hj =>
    (ak j (by omega) (by omega)).trans (k j (by omega))
  have fails : m2.rounds ≤ m.rounds + (stop.toNat - place.toNat) + 2 →
      Blocked m (put m2 11 0) stop.toNat place.toNat wrong := fun r =>
    ⟨fun j hj => by rw [Mem.read_put]; exact (ite_eq_right (by simp; omega)).trans (keeps j hj),
      holds_wrong, r, fun g => absurd g (by decide)⟩
  generalize hT : Spec.Hii.after t.view h.limit h.wide 0 h.many h.start = T at ar
  cases T with
  | none =>
    dsimp only at ar ⊢
    rw [ite_eq_left ar.1]
    refine fails ?_
    have : h.many ≠ 0 := by
      intro z
      unfold Spec.Hii.after at hT
      rw [z, texts_succ, ite_eq_left rfl] at hT; cases hT
    have := a2 this
    omega
  | some e =>
    dsimp only at ar ⊢
    obtain ⟨e1, e2, e3, e4⟩ := ar
    obtain ⟨-, some1, some2⟩ := texts_some hT
    have ne : ¬ m2.read 21 = 0 := by rw [eq_nat, e1]; exact Nat.ne_of_gt (by rw [UInt64.toNat_zero]; omega)
    rw [ite_eq_right ne]
    have k2 : m1.read 11 = 2 ↔ h.kind = 2 := by rw [eq_nat, hd.kind]; exact Iff.rfl
    have nx : (if m1.read 11 = 2 then m2.read 21 else m1.read 15).toNat = if h.kind = 2 then e else h.next := by
      by_cases g : h.kind = 2
      · rw [ite_eq_left (k2.mpr g), ite_eq_left g, e1]
      · rw [ite_eq_right (mt k2.mp g), ite_eq_right g, r15]
    generalize (if m1.read 11 = 2 then m2.read 21 else m1.read 15) = next at nx
    have big : place.toNat < next.toNat ∧ m2.rounds + place.toNat ≤ m.rounds + next.toNat ∧
        (h.kind ≠ 2 → next.toNat = h.next) := by
      rw [nx]
      by_cases g : h.kind = 2
      · rw [ite_eq_left g]; exact ⟨by omega, by omega, fun g' => absurd g g'⟩
      · rw [ite_eq_right g]; exact ⟨by omega, by omega, fun _ => rfl⟩
    have small : m2.rounds ≤ m.rounds + (stop.toNat - place.toNat) + 2 := by
      by_cases z : h.many = 0
      · have : e = h.start := by
          unfold Spec.Hii.after at hT
          rw [z, texts_succ, ite_eq_left rfl] at hT; cases hT; rfl
        omega
      · have := a2 z; omega
    rw [← nx]
    by_cases g : stop.toNat < next.toNat
    · rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr g), ite_eq_left g]
      exact fails small
    · rw [ite_eq_right (mt UInt64.lt_iff_toNat_lt.mp g), ite_eq_right g]
      refine ⟨fun j hj => ?_, ⟨?_, fun _ => ?_⟩, ?_, fun _ => ?_⟩
      · rw [Mem.read_put]; exact (ite_eq_right (by simp; omega)).trans (keeps j hj)
      · rw [Mem.read_put]
        exact ((congrArg UInt64.toNat (ite_eq_right (by decide))).trans
          (congrArg UInt64.toNat (ak 11 (by decide) (by decide)))).trans hd.kind
      · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
        rw [ak 12 (by decide) (by decide), ak 13 (by decide) (by decide), ak 14 (by decide) (by decide),
          ak 16 (by decide) (by decide), ak 17 (by decide) (by decide), ak 18 (by decide) (by decide),
          ak 19 (by decide) (by decide)]
        exact ⟨r12, r13, r14, trivial, r16, r17, r18, r19⟩
      · dsimp only
        rw [ite_eq_right d, Mem.rounds_put]; exact big.2.1
      · exact ⟨⟨big.1, by dsimp only; omega⟩, h, sane, rfl, fun g => (big.2.2 g).symm⟩

end LeanBoot.Core.Hii
