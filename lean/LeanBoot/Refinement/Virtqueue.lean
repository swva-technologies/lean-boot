-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Virtqueue
import LeanBoot.Refinement.Virtqueue.Safe
import LeanBoot.Refinement.Rows

/-!
# The virtio queue: the core that runs keeps the promises

First how the words are read, then the loops, then each linked call beside its specification,
and last the queue as a machine. The words are the firmware's own, so an input of the core is a
whole life: what the words held, how the queue was started, the calls so far, and one more.
-/

namespace LeanBoot.Core.Virtqueue

open LeanBoot.Virtqueue LeanBoot.Spec.Virtqueue
open Mem (word put)
open Rows

variable {w : UInt64} {m m' : Mem w}

/-! ## Reading the words -/

/-- The first `n` buffers, or none if there are not so many. -/
def list (n a0 l0 a1 l1 a2 l2 : UInt64) : List Span :=
  if n.toNat ≤ 3 then
    [⟨a0.toNat, l0.toNat⟩, ⟨a1.toNat, l1.toNat⟩, ⟨a2.toNat, l2.toNat⟩].take n.toNat
  else []

/-- The buffers of a slot, whose lengths say how many there are. -/
noncomputable def buffersAt (m : Mem w) (i : Nat) : List Span :=
  let b := 32 + 8 * i
  list (if m.read (b + 5) = 0 then 1 else if m.read (b + 7) = 0 then 2 else 3)
    (m.read (b + 2)) (m.read (b + 3)) (m.read (b + 4)) (m.read (b + 5)) (m.read (b + 6))
    (m.read (b + 7))

/-- The request in a slot. -/
noncomputable def slotAt (m : Mem w) (i : Nat) : Option Request :=
  if m.read (32 + 8 * i) = 0 then none
  else some ⟨(m.read (32 + 8 * i)).toNat, buffersAt m i, (m.read (32 + 8 * i + 1)).toNat⟩

/-- How many slots there are. -/
noncomputable def count (m : Mem w) : Nat := (m.read 10).toNat

/-- The requests in the words. -/
noncomputable def slotsOf (m : Mem w) : List (Option Request) :=
  (List.range (count m)).map (slotAt m)

/-- The state in the words. -/
noncomputable def state (m : Mem w) : State where
  pool := ⟨(m.read 6).toNat, (m.read 7).toNat - (m.read 6).toNat⟩
  size := (m.read 9).toNat
  slots := slotsOf m
  next := (m.read 3).toNat
  seen := (m.read 4).toNat
  made := (m.read 5).toNat
  broken := m.read 8 ≠ 0

/-- What a call answers in the words, if `good` is its answer once it is done. -/
noncomputable def answer (m : Mem w) (good : Answer) : Answer :=
  if m.read 0 = 0 then good
  else if m.read 0 = 1 then .nothing
  else if m.read 0 = 2 then .refused
  else if m.read 0 = 3 then .full
  else .broken

/-- How many slots there is room for. -/
def places (w : UInt64) : Nat := room w / 2

/-- What the words of a queue have between calls. -/
structure Fine (m : Mem w) : Prop where
  /-- The slots fit. -/
  fits : count m ≤ places w
  /-- There are no more than the largest queue has. -/
  few : count m ≤ most
  /-- The number of the next request is not 0, which means a free slot. -/
  next : m.read 3 ≠ 0
  /-- Word 11 says where to look. -/
  look : (m.read 11).toNat = (state m).look

@[simp] theorem slots_length : (slotsOf m).length = count m := by simp [slotsOf]

theorem slots_get {i : Nat} (h : i < (slotsOf m).length) : (slotsOf m)[i] = slotAt m i := by
  simp [slotsOf]

theorem slots_eq' {l : List (Option Request)} (h : count m = l.length)
    (e : ∀ i, (h : i < l.length) → slotAt m i = l[i]) : slotsOf m = l := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  rw [slots_get]; exact e i h2

theorem slotAt_same {i : Nat} (h : ∀ k < 8, m'.read (32 + 8 * i + k) = m.read (32 + 8 * i + k)) :
    slotAt m' i = slotAt m i := by
  have h0 := h 0 (by decide)
  rw [Nat.add_zero] at h0
  simp only [slotAt, buffersAt, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-- The words that hold no state: those of an answer and of a search. -/
def spare (j : Nat) : Prop := j < 32 ∧ (j < 3 ∨ 12 ≤ j)

theorem state_same (h : ∀ j, ¬ spare j → m'.read j = m.read j) : state m' = state m := by
  have low : ∀ j, 3 ≤ j → j < 12 → m'.read j = m.read j := fun j a b =>
    h j (by unfold spare; omega)
  have s : slotsOf m' = slotsOf m := by
    unfold slotsOf count
    rw [low 10 (by decide) (by decide)]
    congr 1; funext i
    exact slotAt_same fun k _ => h _ (by unfold spare; omega)
  unfold state
  rw [s, low 3 (by decide) (by decide), low 4 (by decide) (by decide),
    low 5 (by decide) (by decide), low 6 (by decide) (by decide), low 7 (by decide) (by decide),
    low 8 (by decide) (by decide), low 9 (by decide) (by decide)]

theorem fine_same (f : Fine m) (h : ∀ j, ¬ spare j → m'.read j = m.read j) : Fine m' where
  fits := by
    have := f.fits
    unfold count at *
    rw [h 10 (by unfold spare; omega)]; exact this
  few := by
    have := f.few
    unfold count at *
    rw [h 10 (by unfold spare; omega)]; exact this
  next := by rw [h 3 (by unfold spare; omega)]; exact f.next
  look := by rw [h 11 (by unfold spare; omega), state_same h]; exact f.look

theorem places_lt {i : Nat} (h : i < places w) :
    2 * i + 1 < room w ∧ i < 2 ^ 61 := by
  have := room_lt w
  unfold places at h; omega

theorem double (m : Mem w) {x : UInt64} (h : x.toNat < places w) :
    (x * 2).toNat = 2 * x.toNat ∧ (x * 2 + 1).toNat = 2 * x.toNat + 1 ∧ x * 2 < slots w ∧
      x * 2 + 1 < slots w := by
  have ⟨a, b⟩ := places_lt h
  have e : (x * 2).toNat = 2 * x.toNat := by
    simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have e' : (x * 2 + 1).toNat = 2 * x.toNat + 1 := by
    simp only [UInt64.toNat_add, e, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  refine ⟨e, e', ?_, ?_⟩ <;> rw [slot_lt m] <;> omega

/-- Word `k` of the first row of a slot. -/
theorem first_part {x k : UInt64} (h : x * 2 < slots w) (e : (x * 2).toNat = 2 * x.toNat)
    (hk : k.toNat < 4) : part m (x * 2) k h hk = m.read (32 + 8 * x.toNat + k.toNat) := by
  rw [part_read, e]; congr 2; omega

/-! ## The loops -/

theorem search_did (f : Fine m) :
    (∀ j, j ≠ 14 → (search m).read j = m.read j) ∧ (search m).rounds ≤ m.rounds + count m ∧
    (((search m).read 14 = 0 ∧ (slotsOf m).findIdx? (·.isNone) = none) ∨
      ∃ i < count m, ((search m).read 14).toNat = i + 1 ∧
        (slotsOf m).findIdx? (·.isNone) = some i) := by
  have fits := f.fits
  have none_ : ∀ i, (slotAt m i).isNone = decide (m.read (32 + 8 * i) = 0) := fun i => by
    unfold slotAt; split <;> simp [*]
  unfold search
  refine loop_rule (P := fun left x m' => x.toNat + left = count m ∧
      (∀ j, j ≠ 14 → m'.read j = m.read j) ∧ m'.read 14 = 0 ∧
      m'.rounds + left = m.rounds + count m ∧ ∀ i < x.toNat, m.read (32 + 8 * i) ≠ 0)
    (Q := fun m' => (∀ j, j ≠ 14 → m'.read j = m.read j) ∧ m'.rounds ≤ m.rounds + count m ∧
      ((m'.read 14 = 0 ∧ (slotsOf m).findIdx? (·.isNone) = none) ∨
        ∃ i < count m, (m'.read 14).toNat = i + 1 ∧
          (slotsOf m).findIdx? (·.isNone) = some i)) ?_ ?_ ?_
  · rintro left x m' ⟨hx, k, z, r, no⟩
    obtain ⟨e, -, c, -⟩ := double m (x := x) (by omega)
    have big := (places_lt (w := w) (i := x.toNat) (by omega)).2
    have x1 : (x + 1).toNat = x.toNat + 1 := by
      rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]; omega
    rw [dite_eq_left c, first_part c e (by decide), Mem.read_tick, k _ (by
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.add_zero]
    by_cases t : m.read (32 + 8 * x.toNat) = 0
    · rw [ite_eq_left t]
      refine ⟨fun j hj => ?_, by simp only [Mem.rounds_put, Mem.rounds_tick]; omega,
        .inr ⟨x.toNat, by omega, ?_, ?_⟩⟩
      · rw [Mem.read_put]; exact (ite_eq_right hj).trans (k j hj)
      · rw [Mem.read_put]; exact (congrArg UInt64.toNat (ite_eq_left rfl)).trans x1
      · rw [List.findIdx?_eq_some_iff_getElem]
        refine ⟨by simp; omega, by rw [slots_get, none_]; simpa using t, fun j hj => ?_⟩
        rw [slots_get, none_]; simpa using no j hj
    · rw [ite_eq_right t]
      refine ⟨by omega, k, z, by simp only [Mem.rounds_tick]; omega, fun i hi => ?_⟩
      by_cases h : i = x.toNat
      · rw [h]; exact t
      · exact no i (by omega)
  · rintro x m' ⟨hx, k, z, r, no⟩
    refine ⟨k, by omega, .inl ⟨z, ?_⟩⟩
    rw [List.findIdx?_eq_none_iff]
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [slots_get, none_]; simpa using no i (by simp at hi; omega)
  · refine ⟨by simp [count], fun j hj => ?_, by simp, by simp [count], by simp⟩
    rw [Mem.read_put]; exact ite_eq_right hj

theorem clear_did (fits : count m ≤ places w) :
    (∀ j < 32, (clear m).read j = m.read j) ∧ (clear m).rounds ≤ m.rounds + count m ∧
      ∀ i < count m, slotAt (clear m) i = none := by
  unfold clear
  refine loop_rule (P := fun left x m' => x.toNat + left = count m ∧
      (∀ j < 32, m'.read j = m.read j) ∧ m'.rounds + left = m.rounds + count m ∧
      ∀ i < x.toNat, m'.read (32 + 8 * i) = 0)
    (Q := fun m' => (∀ j < 32, m'.read j = m.read j) ∧ m'.rounds ≤ m.rounds + count m ∧
      ∀ i < count m, slotAt m' i = none) ?_ ?_ ?_
  · rintro left x m' ⟨hx, k, r, no⟩
    obtain ⟨e, -, c, -⟩ := double m (x := x) (by omega)
    have big := (places_lt (w := w) (i := x.toNat) (by omega)).2
    have x1 : (x + 1).toNat = x.toNat + 1 := by
      rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]; omega
    rw [dite_eq_left c]
    refine ⟨by omega, fun j hj => (write_low hj).trans (k j hj),
      by simp only [write_rounds, Mem.rounds_tick]; omega, fun i hi => ?_⟩
    rw [write_read, e]
    by_cases h : i = x.toNat
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact no i (by omega)
  · rintro x m' ⟨hx, k, r, no⟩
    exact ⟨k, by omega, fun i hi => ite_eq_left (no i (by omega))⟩
  · exact ⟨by simp [count], fun _ _ => rfl, by simp [count], by simp⟩

/-! ## The calls -/

/-- A call in words. -/
inductive Ask where
  /-- `lean_boot_queue_submit`. -/
  | submit (n a0 l0 a1 l1 a2 l2 writable : UInt64)
  /-- `lean_boot_queue_receive`. -/
  | receive (claim : Claim)

/-- The linked call. -/
def Ask.run (m : Mem w) : Ask → Mem w
  | .submit n a0 l0 a1 l1 a2 l2 writable =>
    Virtqueue.submit w n a0 l0 a1 l1 a2 l2 writable m
  | .receive c =>
    Virtqueue.receive w c.index.toUInt64 c.descriptor.toUInt64 c.length.toUInt64 m

/-- What the specification says to the call that the words name. -/
def Ask.step (s : State) : Ask → State × Answer
  | .submit n a0 l0 a1 l1 a2 l2 writable =>
    Spec.Virtqueue.submit s (list n a0 l0 a1 l1 a2 l2) writable.toNat
  | .receive c => Spec.Virtqueue.receive s c

/-- How the caller reads the answer. -/
noncomputable def Ask.reads (m : Mem w) : Ask → Answer
  | .submit .. => answer m (.sent (m.read 2).toNat (m.read 1).toNat
      [((m.read 16).toNat, (m.read 17).toNat), ((m.read 18).toNat, (m.read 19).toNat),
        ((m.read 20).toNat, (m.read 21).toNat)] (m.read 12).toNat (m.read 5).toNat)
  | .receive _ => answer m (.done (m.read 2).toNat (m.read 1).toNat (m.read 13).toNat)

/-- What each linked call does, read from the words before and after it. -/
structure Did (m m' : Mem w) (a : Ask) : Prop where
  /-- The state and the answer are the specification's. -/
  right : (state m', a.reads m') = a.step (state m)
  /-- The words are fit for the next call. -/
  fine : Fine m'
  /-- The rounds are few. -/
  rounds : m'.rounds ≤ m.rounds + most

theorem inPool_eq {a l : UInt64} : inPool m a l = true ↔
    Spec.Virtqueue.inPool (state m).pool ⟨a.toNat, l.toNat⟩ = true ∧ l.toNat < 2 ^ 32 := by
  have h6 : word m 6 = m.read 6 := Mem.word_eq ..
  have h7 : word m 7 = m.read 7 := Mem.word_eq ..
  have p : (state m).pool = ⟨(m.read 6).toNat, (m.read 7).toNat - (m.read 6).toNat⟩ := rfl
  unfold inPool Spec.Virtqueue.inPool
  rw [h6, h7, p]
  generalize m.read 6 = s, m.read 7 = e
  have := s.toNat_lt
  have := e.toNat_lt
  have := a.toNat_lt
  have := l.toNat_lt
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UInt64.le_iff_toNat_le, ne_eq,
    ← UInt64.toNat_inj, UInt64.toNat_sub, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem number_cases (n : UInt64) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 3 < n.toNat := by
  simp only [← UInt64.toNat_inj, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem total_nil : total [] = 0 := rfl

theorem total_cons (b : Span) (l : List Span) : total (b :: l) = b.length + total l := by
  simp [total]

theorem length_le_total {b : Span} : ∀ {l : List Span}, b ∈ l → b.length ≤ total l
  | a :: l, h => by
    rw [total_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (length_le_total h) (Nat.le_add_left _ _)

variable {n a0 l0 a1 l1 a2 l2 writable : UInt64}

/-- The sum of small numbers does not wrap. -/
theorem sum_eq (h0 : l0.toNat < 2 ^ 32) (h1 : l1.toNat < 2 ^ 32) (h2 : l2.toNat < 2 ^ 32) :
    (l0 + l1 + l2).toNat = l0.toNat + l1.toNat + l2.toNat ∧
      (l1 + l2).toNat = l1.toNat + l2.toNat := by
  simp only [UInt64.toNat_add]; omega

theorem allowed_one : allowed m 1 a0 l0 0 0 0 0 writable =
    Spec.Virtqueue.allowed (state m).pool [⟨a0.toNat, l0.toNat⟩] writable.toNat := by
  rw [Bool.eq_iff_iff]
  have w1 : ∀ x : UInt64, writable = x ↔ writable.toNat = x.toNat := fun x =>
    UInt64.toNat_inj.symm
  simp only [allowed, Spec.Virtqueue.allowed, Bool.and_eq_true, Bool.or_eq_true, inPool_eq,
    decide_eq_true_eq, List.all_cons, List.all_nil, List.length_cons, List.length_nil, each,
    total_cons, total_nil, beq_iff_eq, w1, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  constructor
  · rintro ⟨⟨⟨⟨⟨-, p, lt⟩, -⟩, -⟩, -⟩, h⟩
    refine ⟨by decide, by decide, ⟨p, trivial⟩, by omega, ?_⟩
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h
    by_cases z : writable.toNat = 0
    · exact ⟨1, by decide, by simp [z, total]⟩
    · exact ⟨0, by decide, by simp only [List.drop_zero, total_cons, total_nil]; omega⟩
  · rintro ⟨-, -, ⟨p, -⟩, lt, k, le, h⟩
    refine ⟨⟨⟨⟨⟨by decide, p, by omega⟩, .inl (by decide)⟩, .inl (by decide)⟩, ?_⟩, ?_⟩
    · simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    · simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      match k, le with
      | 0, _ => simp only [List.drop_zero, total_cons, total_nil] at h; omega
      | 1, _ => simp [total] at h; omega

theorem allowed_two : allowed m 2 a0 l0 a1 l1 0 0 writable =
    Spec.Virtqueue.allowed (state m).pool [⟨a0.toNat, l0.toNat⟩, ⟨a1.toNat, l1.toNat⟩]
      writable.toNat := by
  rw [Bool.eq_iff_iff]
  have w1 : ∀ x : UInt64, writable = x ↔ writable.toNat = x.toNat := fun x =>
    UInt64.toNat_inj.symm
  simp only [allowed, Spec.Virtqueue.allowed, Bool.and_eq_true, Bool.or_eq_true, inPool_eq,
    decide_eq_true_eq, List.all_cons, List.all_nil, List.length_cons, List.length_nil, each,
    total_cons, total_nil, beq_iff_eq, w1, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  constructor
  · rintro ⟨⟨⟨⟨⟨-, p, lt⟩, q⟩, -⟩, le⟩, h⟩
    replace q := q.resolve_left (by decide)
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h le
    refine ⟨by decide, by decide, ⟨p, q.1, trivial⟩, by omega, ?_⟩
    by_cases z : writable.toNat = 0
    · exact ⟨2, by decide, by simp [z, total]⟩
    by_cases z : writable.toNat = l1.toNat
    · exact ⟨1, by decide, by simp [z, total]⟩
    · exact ⟨0, by decide, by simp only [List.drop_zero, total_cons, total_nil]; omega⟩
  · rintro ⟨-, -, ⟨p, q, -⟩, lt, k, le, h⟩
    refine ⟨⟨⟨⟨⟨by decide, p, by omega⟩, .inr ⟨q, by omega⟩⟩, .inl (by decide)⟩, ?_⟩, ?_⟩
    · simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    · simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      match k, le with
      | 0, _ => simp only [List.drop_zero, total_cons, total_nil] at h; omega
      | 1, _ => simp [total] at h; omega
      | 2, _ => simp [total] at h; omega

theorem allowed_three : allowed m 3 a0 l0 a1 l1 a2 l2 writable =
    Spec.Virtqueue.allowed (state m).pool [⟨a0.toNat, l0.toNat⟩, ⟨a1.toNat, l1.toNat⟩,
      ⟨a2.toNat, l2.toNat⟩] writable.toNat := by
  rw [Bool.eq_iff_iff]
  have w1 : ∀ x : UInt64, writable = x ↔ writable.toNat = x.toNat := fun x =>
    UInt64.toNat_inj.symm
  simp only [allowed, Spec.Virtqueue.allowed, Bool.and_eq_true, Bool.or_eq_true, inPool_eq,
    decide_eq_true_eq, List.all_cons, List.all_nil, List.length_cons, List.length_nil, each,
    total_cons, total_nil, beq_iff_eq, w1, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  constructor
  · rintro ⟨⟨⟨⟨⟨-, p, lt⟩, q⟩, r⟩, le⟩, h⟩
    replace q := q.resolve_left (by decide)
    replace r := r.resolve_left (by decide)
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h le
    refine ⟨by decide, by decide, ⟨p, q.1, r.1, trivial⟩, by omega, ?_⟩
    by_cases z : writable.toNat = 0
    · exact ⟨3, by decide, by simp [z, total]⟩
    by_cases z : writable.toNat = l2.toNat
    · exact ⟨2, by decide, by simp [z, total]⟩
    by_cases z : writable.toNat = l1.toNat + l2.toNat
    · exact ⟨1, by decide, by simp [z, total]⟩
    · exact ⟨0, by decide, by simp only [List.drop_zero, total_cons, total_nil]; omega⟩
  · rintro ⟨-, -, ⟨p, q, r, -⟩, lt, k, le, h⟩
    refine ⟨⟨⟨⟨⟨by decide, p, by omega⟩, .inr ⟨q, by omega⟩⟩, .inr ⟨r, by omega⟩⟩, ?_⟩, ?_⟩
    · simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    · simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      match k, le with
      | 0, _ => simp only [List.drop_zero, total_cons, total_nil] at h; omega
      | 1, _ => simp [total] at h; omega
      | 2, _ => simp [total] at h; omega
      | 3, _ => simp [total] at h; omega

/-- What `submit` does with buffers that are there, as one statement about their list. -/
theorem allowed_eq : allowed m n a0 l0 (if n < 2 then 0 else a1) (if n < 2 then 0 else l1)
      (if n < 3 then 0 else a2) (if n < 3 then 0 else l2) writable =
    Spec.Virtqueue.allowed (state m).pool (list n a0 l0 a1 l1 a2 l2) writable.toNat := by
  rcases number_cases n with rfl | rfl | rfl | rfl | h
  · have : ¬ ((1 : UInt64) ≤ 0) := by decide
    simp [allowed, Spec.Virtqueue.allowed, list, this]
  · exact allowed_one
  · exact allowed_two
  · exact allowed_three
  · have h1 : ¬ n ≤ 3 := by
      rw [UInt64.le_iff_toNat_le]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    simp [allowed, Spec.Virtqueue.allowed, list, h1, show ¬ n.toNat ≤ 3 by omega]

theorem second_eq {l rest next : UInt64} (hl : l.toNat < 2 ^ 32) (hn : next.toNat < 2 ^ 16) :
    (second l rest writable next).toNat = l.toNat + 2 ^ 32 *
      ((if next.toNat = 0 then 0 else 1) + if rest.toNat ≤ writable.toNat then 2 else 0) +
        2 ^ 48 * next.toNat := by
  have z : next = 0 ↔ next.toNat = 0 := UInt64.toNat_inj.symm
  unfold second
  simp only [z, UInt64.le_iff_toNat_le]
  split <;> split <;>
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod] <;> omega

/-- The words that `describe` changes. -/
theorem describe_low {slot : UInt64} {j : Nat} (h : j < 16 ∨ 22 ≤ j) :
    (describe m slot n a0 l0 a1 l1 a2 l2 writable).read j = m.read j := by
  simp only [describe, Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  repeat rw [ite_eq_right (by omega)]

theorem describe_words {slot : UInt64} : let m' := describe m slot n a0 l0 a1 l1 a2 l2 writable
    m'.read 16 = a0 ∧ m'.read 18 = a1 ∧ m'.read 20 = a2 ∧
    m'.read 17 = second l0 (l0 + l1 + l2) writable (if n < 2 then 0 else slot * 3 + 1) ∧
    m'.read 19 = (if n < 2 then 0 else
      second l1 (l1 + l2) writable (if n < 3 then 0 else slot * 3 + 2)) ∧
    m'.read 21 = if n < 3 then 0 else second l2 l2 writable 0 := by
  simp [describe]

/-- What an allowed request has, by how many buffers it has. -/
theorem allowed_facts {pool : Span} {l : List Span} {x : Nat}
    (h : Spec.Virtqueue.allowed pool l x = true) :
    (∀ b ∈ l, 0 < b.length ∧ b.length < 2 ^ 32) ∧ total l < 2 ^ 32 ∧ 0 < l.length := by
  simp only [Spec.Virtqueue.allowed, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨fun b hb => ⟨?_, Nat.lt_of_le_of_lt (length_le_total hb) h.2.2.2.1⟩, h.2.2.2.1, h.1⟩
  have := h.2.2.1 b hb
  simp only [Spec.Virtqueue.inPool, decide_eq_true_eq] at this
  exact this.1

/-- The six words after `describe` are the specification's descriptors, and the words of the
slot hold the list. -/
theorem describe_eq {pool : Span} {slot : UInt64} (hs : slot.toNat < most)
    (h : Spec.Virtqueue.allowed pool (list n a0 l0 a1 l1 a2 l2) writable.toNat = true) :
    let a1' := if n < 2 then 0 else a1
    let l1' := if n < 2 then 0 else l1
    let a2' := if n < 3 then 0 else a2
    let l2' := if n < 3 then 0 else l2
    let m' := describe m slot n a0 l0 a1' l1' a2' l2' writable
    [((m'.read 16).toNat, (m'.read 17).toNat), ((m'.read 18).toNat, (m'.read 19).toNat),
        ((m'.read 20).toNat, (m'.read 21).toNat)] =
      (List.range each).map (descriptor slot.toNat (list n a0 l0 a1 l1 a2 l2) writable.toNat) ∧
    list (if l1' = 0 then 1 else if l2' = 0 then 2 else 3) a0 l0 a1' l1' a2' l2' =
      list n a0 l0 a1 l1 a2 l2 := by
  intro a1' l1' a2' l2' m'
  obtain ⟨e16, e18, e20, e17, e19, e21⟩ :=
    describe_words (m := m) (n := n) (a0 := a0) (l0 := l0) (a1 := a1') (l1 := l1') (a2 := a2')
      (l2 := l2') (writable := writable) (slot := slot)
  obtain ⟨each_, tot, some_⟩ := allowed_facts h
  unfold most at hs
  have s1 : (slot * 3 + 1).toNat = 3 * slot.toNat + 1 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]; omega
  have s2 : (slot * 3 + 2).toNat = 3 * slot.toNat + 2 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]; omega
  have range3 : List.range each = [0, 1, 2] := rfl
  show [((m'.read 16).toNat, (m'.read 17).toNat), ((m'.read 18).toNat, (m'.read 19).toNat),
        ((m'.read 20).toNat, (m'.read 21).toNat)] = _ ∧ _
  rw [show m'.read 16 = _ from e16, show m'.read 17 = _ from e17, show m'.read 18 = _ from e18,
    show m'.read 19 = _ from e19, show m'.read 20 = _ from e20, show m'.read 21 = _ from e21,
    range3]
  clear e16 e17 e18 e19 e20 e21
  have nz : ∀ {x : UInt64}, 0 < x.toNat → ¬ x = 0 := fun h e => by rw [e] at h; simp at h
  rcases number_cases n with rfl | rfl | rfl | rfl | h
  · exact absurd some_ (by simp [list])
  · have L : list 1 a0 l0 a1 l1 a2 l2 = [⟨a0.toNat, l0.toNat⟩] := rfl
    rw [L] at each_ tot ⊢
    have b0 := each_ _ (.head _)
    simp only [total_cons, total_nil] at tot
    refine ⟨?_, rfl⟩
    have := second_eq (l := l0) (rest := l0 + 0 + 0) (writable := writable) (next := 0) b0.2 (by decide)
    simp only [a1', l1', a2', l2', show (1 : UInt64) < 2 from by decide,
      show (1 : UInt64) < 3 from by decide, ite_true, this]
    simp [descriptor, total_cons, total_nil]
  · have L : list 2 a0 l0 a1 l1 a2 l2 = [⟨a0.toNat, l0.toNat⟩, ⟨a1.toNat, l1.toNat⟩] := rfl
    rw [L] at each_ tot ⊢
    have b0 := each_ _ (.head _)
    have b1 := each_ _ (.tail _ (.head _))
    simp only [total_cons, total_nil] at tot
    have t := sum_eq (l2 := 0) b0.2 b1.2 (by decide)
    have A := second_eq (l := l0) (rest := l0 + l1 + 0) (writable := writable) b0.2
      (next := slot * 3 + 1) (by omega)
    have B := second_eq (l := l1) (rest := l1 + 0) (writable := writable) b1.2 (next := 0) (by decide)
    rw [t.1, s1] at A
    rw [t.2] at B
    simp only [a1', l1', a2', l2', show ¬ (2 : UInt64) < 2 from by decide,
      show (2 : UInt64) < 3 from by decide, ite_true, ite_false, A, B, ite_eq_right (nz b1.1)]
    refine ⟨?_, rfl⟩
    simp [descriptor, total_cons, total_nil, each]
  · have L : list 3 a0 l0 a1 l1 a2 l2 =
        [⟨a0.toNat, l0.toNat⟩, ⟨a1.toNat, l1.toNat⟩, ⟨a2.toNat, l2.toNat⟩] := rfl
    rw [L] at each_ tot ⊢
    have b0 := each_ _ (.head _)
    have b1 := each_ _ (.tail _ (.head _))
    have b2 := each_ _ (.tail _ (.tail _ (.head _)))
    simp only [total_cons, total_nil] at tot
    have t := sum_eq b0.2 b1.2 b2.2
    have A := second_eq (l := l0) (rest := l0 + l1 + l2) (writable := writable) b0.2
      (next := slot * 3 + 1) (by omega)
    have B := second_eq (l := l1) (rest := l1 + l2) (writable := writable) b1.2
      (next := slot * 3 + 2) (by omega)
    have C := second_eq (l := l2) (rest := l2) (writable := writable) b2.2 (next := 0) (by decide)
    rw [t.1, s1] at A
    rw [t.2, s2] at B
    simp only [a1', l1', a2', l2', show ¬ (3 : UInt64) < 2 from by decide,
      show ¬ (3 : UInt64) < 3 from by decide, ite_false, A, B, C, ite_eq_right (nz b1.1),
      ite_eq_right (nz b2.1)]
    refine ⟨?_, rfl⟩
    simp [descriptor, total_cons, total_nil, each, Nat.add_assoc]
  · exact absurd some_ (by simp [list, show ¬ n.toNat ≤ 3 by omega])

/-- A call that only leaves an answer. -/
theorem said {m' : Mem w} {a : Ask} {x : Answer} {v : UInt64} (f : Fine m)
    (keep : ∀ j, ¬ spare j → m'.read j = m.read j) (r : m'.rounds ≤ m.rounds + most)
    (e : a.step (state m) = (state m, x)) (reads : ∀ good, answer (put m' 0 v) good = x) :
    Did m (put m' 0 v) a where
  right := by
    have keep' : ∀ j, ¬ spare j → (put m' 0 v).read j = m.read j := fun j h => by
      rw [Mem.read_put, ite_eq_right (fun z => h (by subst z; exact ⟨by decide, .inl (by decide)⟩))]
      exact keep j h
    rw [e, state_same keep']
    cases a <;> exact congrArg _ (reads _)
  fine := fine_same f fun j h => by
    rw [Mem.read_put, ite_eq_right (fun z => h (by subst z; exact ⟨by decide, .inl (by decide)⟩))]
    exact keep j h
  rounds := r

theorem slotAt_out {i : Nat} (r : m.read (32 + 8 * i) = 0) : slotAt m i = none := ite_eq_left r

/-- The words after a slot was filled. -/
structure Placed (m m' : Mem w) (i : Nat) (slot n a0 l0 a1 l1 a2 l2 writable : UInt64) : Prop where
  /-- What stays. -/
  own : ∀ j, j = 4 ∨ (6 ≤ j ∧ j < 12) → m'.read j = m.read j
  /-- The slot, and all others. -/
  up : ∀ j, 32 ≤ j → m'.read j =
      if j = 32 + 8 * i + 0 then m.read 3 else if j = 32 + 8 * i + 1 then writable
      else if j = 32 + 8 * i + 2 then a0 else if j = 32 + 8 * i + 3 then l0
      else if j = 32 + 8 * i + 4 then a1 else if j = 32 + 8 * i + 5 then l1
      else if j = 32 + 8 * i + 6 then a2 else if j = 32 + 8 * i + 7 then l2
      else m.read j
  /-- The descriptors. -/
  mid : ∃ d : Mem w, ∀ j, 16 ≤ j → j < 32 →
    m'.read j = (describe d slot n a0 l0 a1 l1 a2 l2 writable).read j
  /-- The answer and the counters. -/
  low : m'.read 0 = 0 ∧ m'.read 1 = m.read 3 ∧ m'.read 2 = slot ∧ m'.read 3 = m.read 3 + 1 ∧
    m'.read 5 = (m.read 5 + 1) % 65536 ∧ m'.read 12 = m.read 5 % m.read 9
  /-- There is no loop. -/
  rounds : m'.rounds = m.rounds

/-- The last stores of `place`. -/
theorem last_read {d : Mem w} {a b c e f : UInt64} (j : Nat) :
    (put (put (put (put (put (put d 1 a) 2 b) 3 c) 5 e) 12 f) 0 0).read j =
      if j = 0 then 0 else if j = 12 then f else if j = 5 then e else if j = 3 then c
      else if j = 2 then b else if j = 1 then a else d.read j := by
  simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]

/-- The two rows of a slot. -/
theorem rows_read {i : Nat} {slot x : UInt64} (hs : slot.toNat = i) (hi : i < places w)
    {h : slot * 2 < slots w} {h' : slot * 2 + 1 < slots w} (j : Nat) :
    (write (write m (slot * 2) x writable a0 l0 h) (slot * 2 + 1) a1 l1 a2 l2 h').read j =
      if j = 32 + 8 * i + 0 then x else if j = 32 + 8 * i + 1 then writable
      else if j = 32 + 8 * i + 2 then a0 else if j = 32 + 8 * i + 3 then l0
      else if j = 32 + 8 * i + 4 then a1 else if j = 32 + 8 * i + 5 then l1
      else if j = 32 + 8 * i + 6 then a2 else if j = 32 + 8 * i + 7 then l2
      else m.read j := by
  obtain ⟨e, e', -, -⟩ := double m (x := slot) (by omega)
  by_cases c : j < 32 + 8 * i ∨ 32 + 8 * i + 8 ≤ j
  · rw [write_read, write_read, e, e', hs]
    repeat rw [ite_eq_right (by omega)]
  · obtain ⟨k, hk, rfl⟩ : ∃ k < 8, j = 32 + 8 * i + k := ⟨j - (32 + 8 * i), by omega, by omega⟩
    rw [write_read, write_read, e, e', hs]
    simp only [Nat.add_left_cancel_iff]
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [show 32 + 4 * (2 * i) = 32 + 8 * i + 0 by omega,
        show ∀ a, 32 + 8 * i + 0 + a = 32 + 8 * i + a from fun _ => rfl,
        Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true, ite_false]
    | 4, _ | 5, _ | 6, _ | 7, _ =>
      simp only [show 32 + 4 * (2 * i + 1) = 32 + 8 * i + 4 by omega, Nat.add_assoc,
        Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.reduceAdd, ite_true, ite_false]

theorem place_words {i : Nat} {slot : UInt64} (hs : slot.toNat = i) (hi : i < places w)
    (h : slot * 2 < slots w) (h' : slot * 2 + 1 < slots w) :
    Placed m (place m slot n a0 l0 a1 l1 a2 l2 writable h h') i slot n a0 l0 a1 l1 a2 l2
      writable := by
  have rds : (place m slot n a0 l0 a1 l1 a2 l2 writable h h').rounds = m.rounds := by
    simp [place, describe]
  have rr := rows_read (m := m) (a0 := a0) (l0 := l0) (a1 := a1) (l1 := l1) (a2 := a2) (l2 := l2)
    (writable := writable) (x := m.read 3) hs hi (h := h) (h' := h')
  have hm : ∀ j, (place m slot n a0 l0 a1 l1 a2 l2 writable h h').read j = _ := fun j => by
    unfold place
    simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    exact last_read j
  generalize place m slot n a0 l0 a1 l1 a2 l2 writable h h' = m' at rds hm
  generalize write (write m (slot * 2) (m.read 3) writable a0 l0 h)
      (slot * 2 + 1) a1 l1 a2 l2 h' = q at hm rr
  constructor
  · intro j _
    rw [hm, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), describe_low (.inl (by omega)), rr]
    repeat rw [ite_eq_right (by omega)]
  · intro j hj
    rw [hm, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), describe_low (.inr (by omega)), rr]
  · refine ⟨q, fun j _ _ => ?_⟩
    rw [hm, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [hm]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact rds

/-- What filling a slot does. -/
theorem place_did (f : Fine m) {i : Nat} (hi : i < count m) {slot : UInt64}
    (hs : slot.toNat = i)
    (al : Spec.Virtqueue.allowed (state m).pool (list n a0 l0 a1 l1 a2 l2) writable.toNat = true)
    (top : m.read 3 ≠ 18446744073709551615)
    (p : Placed m m' i slot n a0 l0 (if n < 2 then 0 else a1) (if n < 2 then 0 else l1)
      (if n < 3 then 0 else a2) (if n < 3 then 0 else l2) writable) :
    state m' = { state m with
        slots := (slotsOf m).set i
          (some ⟨(m.read 3).toNat, list n a0 l0 a1 l1 a2 l2, writable.toNat⟩)
        next := (m.read 3).toNat + 1
        made := ((m.read 5).toNat + 1) % 2 ^ 16 } ∧
    (Ask.submit n a0 l0 a1 l1 a2 l2 writable).reads m' =
      .sent i (m.read 3).toNat
        ((List.range each).map (descriptor i (list n a0 l0 a1 l1 a2 l2) writable.toNat))
        ((m.read 5).toNat % (m.read 9).toNat) (((m.read 5).toNat + 1) % 2 ^ 16) ∧
    Fine m' := by
  have few := f.few
  have fits := f.fits
  obtain ⟨own, up, ⟨d, mid⟩, ⟨m0, m1, m2, m3, m5, m12⟩, -⟩ := p
  have de := describe_eq (m := d) (slot := slot) (by omega) al
  dsimp only at de
  generalize (if n < 2 then 0 else a1) = b1, (if n < 2 then 0 else l1) = k1,
    (if n < 3 then 0 else a2) = b2, (if n < 3 then 0 else l2) = k2 at de mid up
  have t3 : (m.read 3 + 1).toNat = (m.read 3).toNat + 1 := by
    have := (m.read 3).toNat_lt
    have : (m.read 3).toNat ≠ 18446744073709551615 := fun x => top (UInt64.toNat_inj.mp x)
    rw [UInt64.toNat_add, UInt64.toNat_one]; omega
  have t5 : ((m.read 5 + 1) % 65536).toNat = ((m.read 5).toNat + 1) % 2 ^ 16 := by
    simp only [UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
    omega
  have sl : slotsOf m' = (slotsOf m).set i
        (some ⟨(m.read 3).toNat, list n a0 l0 a1 l1 a2 l2, writable.toNat⟩) := by
    refine slots_eq' (by simp [count, own 10 (by omega)]) fun j hj => ?_
    rw [List.getElem_set]
    split
    next x =>
      subst x
      have q0 := up (32 + 8 * i + 0) (by omega)
      have q1 := up (32 + 8 * i + 1) (by omega)
      have q2 := up (32 + 8 * i + 2) (by omega)
      have q3 := up (32 + 8 * i + 3) (by omega)
      have q4 := up (32 + 8 * i + 4) (by omega)
      have q5 := up (32 + 8 * i + 5) (by omega)
      have q6 := up (32 + 8 * i + 6) (by omega)
      have q7 := up (32 + 8 * i + 7) (by omega)
      simp only [Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true, ite_false]
        at q0 q1 q2 q3 q4 q5 q6 q7
      unfold slotAt buffersAt
      dsimp only
      rw [show 32 + 8 * i = 32 + 8 * i + 0 from rfl, q0, ite_eq_right f.next]
      simp only [Nat.add_zero]
      rw [q1, q2, q3, q4, q5, q6, q7, de.2]
    next x =>
      rw [slots_get]
      refine slotAt_same fun k hk => ?_
      rw [up _ (by omega)]
      repeat rw [ite_eq_right (by omega)]
  have st : state m' = { state m with
        slots := (slotsOf m).set i
          (some ⟨(m.read 3).toNat, list n a0 l0 a1 l1 a2 l2, writable.toNat⟩)
        next := (m.read 3).toNat + 1
        made := ((m.read 5).toNat + 1) % 2 ^ 16 } := by
    unfold state
    rw [sl, own 4 (by omega), own 6 (by omega), own 7 (by omega), own 8 (by omega),
      own 9 (by omega), m3, m5, t3, t5]
  refine ⟨st, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · unfold Ask.reads answer
    dsimp only
    rw [ite_eq_left m0, m1, m2, m5, m12, t5, UInt64.toNat_mod,
      mid 16 (by decide) (by decide), mid 17 (by decide) (by decide),
      mid 18 (by decide) (by decide), mid 19 (by decide) (by decide),
      mid 20 (by decide) (by decide), mid 21 (by decide) (by decide), de.1, hs]
  · unfold count at *; rw [own 10 (by omega)]; exact fits
  · unfold count at *; rw [own 10 (by omega)]; exact few
  · rw [m3]; intro z; rw [z] at t3; simp at t3
  · rw [own 11 (by omega), st]; exact f.look

theorem submit_did (f : Fine m) :
    Did m (submit w n a0 l0 a1 l1 a2 l2 writable m) (.submit n a0 l0 a1 l1 a2 l2 writable) := by
  have rfl' : ∀ j, ¬ spare j → m.read j = m.read j := fun _ _ => rfl
  have w8 : word m 8 = m.read 8 := Mem.word_eq ..
  unfold submit
  dsimp only
  rw [allowed_eq, w8]
  by_cases b : m.read 8 = 0
  case neg =>
    rw [ite_eq_right b]
    refine said (x := .broken) f rfl' (Nat.le_add_right _ _) ?_ (by simp [answer])
    simp [Ask.step, Spec.Virtqueue.submit, state, b]
  rw [ite_eq_left b]
  have nb : (state m).broken = false := by simp [state, b]
  by_cases al : Spec.Virtqueue.allowed (state m).pool (list n a0 l0 a1 l1 a2 l2)
      writable.toNat = true
  case neg =>
    rw [ite_eq_right al]
    refine said (x := .refused) f rfl' (Nat.le_add_right _ _) ?_ (by simp [answer])
    simp [Ask.step, Spec.Virtqueue.submit, nb, al]
  rw [ite_eq_left al]
  obtain ⟨keep, rds, found⟩ := search_did f
  have rds' : (search m).rounds ≤ m.rounds + most := by have := f.few; omega
  have keep' : ∀ j, ¬ spare j → (search m).read j = m.read j := fun j h =>
    keep j fun z => h (by subst z; exact ⟨by decide, .inr (by decide)⟩)
  have st := state_same keep'
  have f' := fine_same f keep'
  have cnt : count (search m) = count m := by unfold count; rw [keep 10 (by decide)]
  have w14 : word (search m) 14 = (search m).read 14 := Mem.word_eq ..
  have w3 : word (search m) 3 = m.read 3 := (Mem.word_eq ..).trans (keep 3 (by decide))
  simp only [w14, w3]
  have top : 2 ^ 64 ≤ (state m).next + 1 ↔ m.read 3 = 18446744073709551615 := by
    rw [← UInt64.toNat_inj]
    show 2 ^ 64 ≤ (m.read 3).toNat + 1 ↔ _
    have := (m.read 3).toNat_lt
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  rcases found with ⟨z, no⟩ | ⟨i, hi, z, e⟩
  · rw [dite_eq_right (fun h => h.1 z)]
    refine said (x := .full) f keep' rds' ?_ (by simp [answer])
    simp only [Ask.step, Spec.Virtqueue.submit, nb, al, show (state m).slots = slotsOf m from rfl,
      no]
    simp
  · have ne : (search m).read 14 ≠ 0 := fun x => by rw [x] at z; simp at z
    have s : ((search m).read 14 - 1).toNat = i := by
      have := ((search m).read 14).toNat_lt
      simp only [UInt64.toNat_sub, UInt64.toNat_one]; omega
    have fits := f.fits
    obtain ⟨-, -, c1, c2⟩ := double m (x := (search m).read 14 - 1) (by omega)
    by_cases t : m.read 3 = 18446744073709551615
    · rw [dite_eq_right (fun h => h.2.1 t)]
      refine said (x := .full) f keep' rds' ?_ (by simp [answer])
      simp only [Ask.step, Spec.Virtqueue.submit, nb, al, show (state m).slots = slotsOf m from rfl,
        e, ite_eq_left (top.mpr t)]
      simp
    · rw [dite_eq_left ⟨ne, t, c1, c2⟩]
      have k3 := keep 3 (by decide)
      have k5 := keep 5 (by decide)
      have k9 := keep 9 (by decide)
      have p := place_words (m := search m) (n := n) (a0 := a0) (l0 := l0)
        (a1 := if n < 2 then 0 else a1) (l1 := if n < 2 then 0 else l1)
        (a2 := if n < 3 then 0 else a2) (l2 := if n < 3 then 0 else l2) (writable := writable)
        s (by omega) c1 c2
      have p4 := p.rounds
      obtain ⟨p1, p2, p3⟩ := place_did f' (by rw [cnt]; exact hi) s
        (by rw [st]; exact al) (by rw [k3]; exact t) p
      refine ⟨?_, p3, by show (place ..).rounds ≤ _; rw [p4]; exact rds'⟩
      rw [p1, p2, st, k3, k5, k9, show slotsOf (search m) = slotsOf m from congrArg State.slots st]
      simp only [Ask.step, Spec.Virtqueue.submit, nb, al, show (state m).slots = slotsOf m from rfl,
        e, ite_eq_right (fun x => t (top.mp x))]
      simp [state]

theorem distrust_did (f : Fine m) {c : Claim}
    (e : Spec.Virtqueue.receive (state m) c = ({ state m with broken := true }, .broken)) :
    Did m (distrust m) (.receive c) where
  right := by
    have r : ∀ j, j ≠ 0 → j ≠ 8 → (distrust m).read j = m.read j := fun j h0 h8 => by
      simp only [distrust, Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
        ite_eq_right h0, ite_eq_right h8]
    have s : slotsOf (distrust m) = slotsOf m := by
      unfold slotsOf count
      rw [r 10 (by decide) (by decide)]
      congr 1; funext i
      exact slotAt_same fun k _ => r _ (by omega) (by omega)
    have r8 : (distrust m).read 8 = 1 := by simp [distrust]
    have r0 : (distrust m).read 0 = 4 := by simp [distrust]
    simp only [Ask.step, e, Ask.reads, answer, r0]
    unfold state
    rw [s, r8, r 3 (by decide) (by decide), r 4 (by decide) (by decide),
      r 5 (by decide) (by decide), r 6 (by decide) (by decide), r 7 (by decide) (by decide),
      r 9 (by decide) (by decide)]
    simp
  fine := by
    have r : ∀ j, j ≠ 0 → j ≠ 8 → (distrust m).read j = m.read j := fun j h0 h8 => by
      simp only [distrust, Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
        ite_eq_right h0, ite_eq_right h8]
    have c : count (distrust m) = count m := by
      unfold count; rw [r 10 (by decide) (by decide)]
    refine ⟨c ▸ f.fits, c ▸ f.few, ?_, ?_⟩
    · rw [r 3 (by decide) (by decide)]; exact f.next
    · rw [r 11 (by decide) (by decide)]
      refine f.look.trans ?_
      simp only [State.look, state]
      rw [r 4 (by decide) (by decide), r 9 (by decide) (by decide)]
  rounds := Nat.le_add_right _ _

theorem receive_did (f : Fine m) (c : Claim) :
    Did m (Virtqueue.receive w c.index.toUInt64 c.descriptor.toUInt64 c.length.toUInt64 m)
      (.receive c) := by
  have rfl' : ∀ j, ¬ spare j → m.read j = m.read j := fun _ _ => rfl
  have few := f.few
  have fits := f.fits
  have w4 : word m 4 = m.read 4 := Mem.word_eq ..
  have w8 : word m 8 = m.read 8 := Mem.word_eq ..
  have w9 : word m 9 = m.read 9 := Mem.word_eq ..
  have w10 : word m 10 = m.read 10 := Mem.word_eq ..
  unfold Virtqueue.receive
  dsimp only
  simp only [w4, w8, w10]
  by_cases b : m.read 8 = 0
  case neg =>
    rw [ite_eq_right b]
    refine said (x := .broken) f rfl' (Nat.le_add_right _ _) ?_ (by simp [answer])
    simp [Ask.step, Spec.Virtqueue.receive, state, b]
  rw [ite_eq_left b]
  have nb : (state m).broken = false := by simp [state, b]
  have ix : c.index.toUInt64 = m.read 4 ↔ c.index.toNat = (state m).seen := by
    rw [← UInt64.toNat_inj, UInt16.toNat_toUInt64]; rfl
  by_cases i : c.index.toNat = (state m).seen
  · rw [ite_eq_left (ix.mpr i)]
    refine said (x := .nothing) f rfl' (Nat.le_add_right _ _) ?_ (by simp [answer])
    simp [Ask.step, Spec.Virtqueue.receive, nb, i]
  rw [ite_eq_right (fun x => i (ix.mp x))]
  have dn : c.descriptor.toUInt64.toNat = c.descriptor.toNat := UInt32.toNat_toUInt64 _
  have ln : c.length.toUInt64.toNat = c.length.toNat := UInt32.toNat_toUInt64 _
  generalize c.descriptor.toUInt64 = d at dn
  generalize c.length.toUInt64 = l at ln
  have d3 : (d / 3).toNat = c.descriptor.toNat / 3 := by
    rw [UInt64.toNat_div, dn]; rfl
  have m3 : d % 3 = 0 ↔ c.descriptor.toNat % 3 = 0 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod, dn]; rfl
  have lt : d / 3 < m.read 10 ↔ c.descriptor.toNat / 3 < count m := by
    rw [UInt64.lt_iff_toNat_lt, d3]; rfl
  have sl : ∀ j, j < count m → (state m).slots[j]? = some (slotAt m j) := fun j hj => by
    show (slotsOf m)[j]? = _
    rw [List.getElem?_eq_getElem (by simpa using hj), slots_get]
  have bad : (state m).holds c.descriptor.toNat = none →
      Did m (distrust m) (.receive c) := fun h =>
    distrust_did f (by simp [Spec.Virtqueue.receive, nb, i, h])
  by_cases ok : c.descriptor.toNat % 3 = 0 ∧ c.descriptor.toNat / 3 < count m
  case neg =>
    rw [dite_eq_right (fun h => ok ⟨m3.mp h.1, lt.mp h.2.1⟩)]
    refine bad ?_
    unfold State.holds
    split
    next z =>
      have : ¬ c.descriptor.toNat / each < count m := fun h => ok ⟨z, h⟩
      rw [List.getElem?_eq_none (by show (slotsOf m).length ≤ _; simp; omega)]
      rfl
    next => rfl
  obtain ⟨e, -, c1, -⟩ := double m (x := d / 3) (by omega)
  rw [dite_eq_left ⟨m3.mpr ok.1, lt.mpr ok.2, c1⟩]
  have hold : (state m).holds c.descriptor.toNat = slotAt m (c.descriptor.toNat / 3) := by
    unfold State.holds
    rw [ite_eq_left (show _ % each = 0 from ok.1), show c.descriptor.toNat / each = _ / 3 from rfl,
      sl _ ok.2]
    rfl
  have p0 := first_part (m := m) c1 e (k := 0) (by decide)
  have p1 := first_part (m := m) c1 e (k := 1) (by decide)
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.add_zero, d3] at p0 p1
  rw [p0, p1]
  generalize hj : c.descriptor.toNat / 3 = j at *
  by_cases z : m.read (32 + 8 * j) = 0
  · rw [ite_eq_right (fun h => h.1 z)]
    exact bad (hold.trans (ite_eq_left z))
  have hr : slotAt m j =
      some ⟨(m.read (32 + 8 * j)).toNat, buffersAt m j, (m.read (32 + 8 * j + 1)).toNat⟩ :=
    ite_eq_right z
  rw [hr] at hold
  by_cases le : c.length.toNat ≤ (m.read (32 + 8 * j + 1)).toNat
  case neg =>
    rw [ite_eq_right (fun h => le (by rw [← ln, ← UInt64.le_iff_toNat_le]; exact h.2))]
    exact distrust_did f (by simp [Spec.Virtqueue.receive, nb, i, hold, le])
  rw [ite_eq_left ⟨z, by rw [UInt64.le_iff_toNat_le, ln]; exact le⟩]
  have step : Spec.Virtqueue.receive (state m) c =
      ({ state m with slots := (slotsOf m).set j none, seen := ((m.read 4).toNat + 1) % 2 ^ 16 },
        .done j (m.read (32 + 8 * j)).toNat c.length.toNat) := by
    unfold Spec.Virtqueue.receive
    simp only [nb, i, hold, le, show c.descriptor.toNat / each = j from hj]
    rfl
  have at0 : (32 + d / 3 * 2 * 4 + 0).toNat = 32 + 8 * j := by
    rw [index_eq m c1 (by decide), e, d3]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  generalize hs : setPart m (d / 3 * 2) 0 0 c1 = s
  have rs : ∀ k, s.read k = if k = 32 + 8 * j then 0 else m.read k := fun k => by
    rw [← hs, setPart, Mem.read_set, at0]
  have rr : s.rounds = m.rounds := by rw [← hs]; rfl
  have t4 : ((m.read 4 + 1) % 65536).toNat = ((m.read 4).toNat + 1) % 2 ^ 16 := by
    simp only [UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
    omega
  have w9' : ∀ x y z' : UInt64, word (put (put (put s 1 x) 2 y) 13 z') 9 = m.read 9 :=
    fun x y z' => by simp [rs]; omega
  rw [w9']
  generalize hm : put (put (put (put (put (put s 1 _) 2 _) 13 _) 4 _) 11 _) 0 0 = m'
  have m0 : m'.read 0 = 0 := by rw [← hm]; simp
  have m1 : m'.read 1 = m.read (32 + 8 * j) := by rw [← hm]; simp
  have m2 : m'.read 2 = d / 3 := by rw [← hm]; simp
  have m13 : m'.read 13 = l := by rw [← hm]; simp
  have m4 : m'.read 4 = (m.read 4 + 1) % 65536 := by rw [← hm]; simp
  have m11 : m'.read 11 = (m.read 4 + 1) % 65536 % m.read 9 := by rw [← hm]; simp
  have own : ∀ k, k = 3 ∨ (5 ≤ k ∧ k < 11) ∨ 32 ≤ k →
      m'.read k = if k = 32 + 8 * j then 0 else m.read k := fun k _ => by
    rw [← hm, ← rs]
    simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    repeat rw [ite_eq_right (by omega)]
  have own' : ∀ k, k = 3 ∨ (5 ≤ k ∧ k < 11) → m'.read k = m.read k := fun k h => by
    rw [own k (by omega), ite_eq_right (by omega)]
  have rds : m'.rounds = m.rounds := by rw [← hm]; exact rr
  clear hm hs rs
  have sl' : slotsOf m' = (slotsOf m).set j none := by
    refine slots_eq' (by simp [count, own' 10 (by omega)]) fun k hk => ?_
    rw [List.getElem_set]
    split
    next x => subst x; exact ite_eq_left (by rw [own _ (by omega), ite_eq_left rfl])
    next x =>
      rw [slots_get]
      exact slotAt_same fun q hq => by rw [own _ (by omega), ite_eq_right (by omega)]
  have st : state m' = { state m with
      slots := (slotsOf m).set j none, seen := ((m.read 4).toNat + 1) % 2 ^ 16 } := by
    unfold state
    rw [sl', own' 3 (by omega), own' 5 (by omega), own' 6 (by omega), own' 7 (by omega),
      own' 8 (by omega), own' 9 (by omega), m4, t4]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, by rw [rds]; exact Nat.le_add_right _ _⟩
  · simp only [Ask.step, step, st, Ask.reads, answer, ite_eq_left m0, m1, m2, m13, ln, d3]
  · unfold count at *; rw [own' 10 (by omega)]; exact fits
  · unfold count at *; rw [own' 10 (by omega)]; exact few
  · rw [own' 3 (by omega)]; exact f.next
  · rw [m11, UInt64.toNat_mod, t4, st]; rfl

theorem Ask.did (f : Fine m) (a : Ask) : Did m (a.run m) a := by
  cases a with
  | submit => exact submit_did f
  | receive c => exact receive_did f c

/-! ## Beside the specification -/

/-- How much memory the firmware keeps for a queue. -/
structure Sizes where
  /-- In words. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat

/-- The words before anything was done. -/
def Sizes.mem (c : Sizes) (earlier : Nat → UInt64) : Mem c.words :=
  ⟨Array.ofFn fun i : Fin c.words.toNat => earlier i, by simp, c.enough, 0⟩

/-- How a queue is started, and what the words held before. -/
structure Begin where
  /-- What they held. -/
  earlier : Nat → UInt64
  /-- How many descriptors the device has. -/
  offered : UInt64
  /-- Where the pool starts. -/
  first : UInt64
  /-- How long it is. -/
  length : UInt64

/-- The words after the start. -/
def Begin.now (b : Begin) (c : Sizes) : Mem c.words :=
  start c.words b.offered b.first b.length (c.mem b.earlier)

/-- The state that the start should lead to. -/
def Begin.leads (b : Begin) (room : Nat) : State :=
  fresh room b.offered.toNat ⟨b.first.toNat, b.length.toNat⟩

theorem sizeFor_eq (offered : UInt64) :
    (sizeFor offered).toNat = Spec.Virtqueue.sizeFor offered.toNat := by
  unfold sizeFor Spec.Virtqueue.sizeFor
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  repeat' split
  all_goals rfl

theorem sizeFor_le (offered : Nat) : Spec.Virtqueue.sizeFor offered ≤ 64 := by
  unfold Spec.Virtqueue.sizeFor
  repeat' split
  all_goals decide

theorem start_did (m : Mem w) (offered first length : UInt64) :
    state (start w offered first length m) =
      fresh (places w) offered.toNat ⟨first.toNat, length.toNat⟩ ∧
    Fine (start w offered first length m) ∧
    ((start w offered first length m).read 0 = 0 ↔
      (state (start w offered first length m)).size ≠ 0) ∧
    (start w offered first length m).rounds ≤ m.rounds + most := by
  have sm := slots_eq m
  have sizes := sizeFor_eq offered
  have le := sizeFor_le offered.toNat
  have fits : length ≤ 18446744073709551615 - first ↔ first.toNat + length.toNat < 2 ^ 64 := by
    have := first.toNat_lt
    simp only [UInt64.le_iff_toNat_le, UInt64.toNat_sub, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]; omega
  unfold start
  dsimp only
  generalize hz : (if length ≤ 18446744073709551615 - first then sizeFor offered else 0) = size
  generalize hz' : (if first.toNat + length.toNat < 2 ^ 64 then
    Spec.Virtqueue.sizeFor offered.toNat else 0) = size'
  have ez : size.toNat = size' := by
    rw [← hz, ← hz']
    by_cases h : first.toNat + length.toNat < 2 ^ 64
    · rw [ite_eq_left h, ite_eq_left (fits.mpr h), sizes]
    · rw [ite_eq_right h, ite_eq_right (fun x => h (fits.mp x))]; rfl
  have le' : size' ≤ 64 := by rw [← hz']; split <;> omega
  have z0 : size = 0 ↔ size' = 0 := by rw [← UInt64.toNat_inj, ez]; rfl
  have no : size' ≠ 0 → first.toNat + length.toNat < 2 ^ 64 := fun h => by
    rw [← hz'] at h; split at h
    · assumption
    · exact absurd rfl h
  generalize hc : (if size / 3 ≤ slots w / 2 then size / 3 else slots w / 2) = n
  have en : n.toNat = min (size' / each) (places w) := by
    have a : (size / 3).toNat = size' / 3 := by rw [UInt64.toNat_div, ez]; rfl
    have b : (slots w / 2).toNat = places w := by rw [UInt64.toNat_div, sm]; rfl
    rw [← hc]
    simp only [UInt64.le_iff_toNat_le, a, b, each]
    split <;> simp only [a, b] <;> omega
  generalize hm : put (put (put (put (put (put (put (put (put (put m 3 1) 4 0) 5 0) 6 _) 7 _) 8 0)
    9 size) 10 n) 11 0) 0 (if size = 0 then 2 else 0) = m1
  have r0 : m1.read 0 = if size = 0 then 2 else 0 := by rw [← hm]; simp
  have r3 : m1.read 3 = 1 := by rw [← hm]; simp
  have r4 : m1.read 4 = 0 := by rw [← hm]; simp
  have r5 : m1.read 5 = 0 := by rw [← hm]; simp
  have r6 : m1.read 6 = if size = 0 then 0 else first := by rw [← hm]; simp
  have r7 : m1.read 7 = (if size = 0 then 0 else first) + if size = 0 then 0 else length := by
    rw [← hm]; simp
  have r8 : m1.read 8 = 0 := by rw [← hm]; simp
  have r9 : m1.read 9 = size := by rw [← hm]; simp
  have r10 : m1.read 10 = n := by rw [← hm]; simp
  have r11 : m1.read 11 = 0 := by rw [← hm]; simp
  have rr : m1.rounds = m.rounds := by rw [← hm]; rfl
  clear hm
  have cn : count m1 = min (size' / each) (places w) := by unfold count; rw [r10, en]
  obtain ⟨k, r, sl⟩ := clear_did (m := m1) (by rw [cn]; exact Nat.min_le_right _ _)
  generalize clear m1 = m2 at k r sl
  have cn2 : count m2 = min (size' / each) (places w) := by
    rw [← cn]; unfold count; rw [k 10 (by decide)]
  have st : state m2 = fresh (places w) offered.toNat ⟨first.toNat, length.toNat⟩ := by
    have s2 : slotsOf m2 = List.replicate (min (size' / each) (places w)) none := by
      refine slots_eq' (by simpa using cn2) fun i hi => ?_
      rw [List.getElem_replicate]
      exact sl i (by simpa [cn] using hi)
    unfold state fresh
    simp only [hz', s2, k 3 (by decide), k 4 (by decide), k 5 (by decide), k 6 (by decide),
      k 7 (by decide), k 8 (by decide), k 9 (by decide), r3, r4, r5, r6, r7, r8, r9, ez]
    by_cases h : size' = 0
    · simp [h, z0.mpr h]
    · have := no h
      have ne := fun x => h (z0.mp x)
      simp only [ite_eq_right h, ite_eq_right ne, UInt64.toNat_add]
      rw [Nat.mod_eq_of_lt this, Nat.add_sub_cancel_left]
      rfl
  refine ⟨st, ⟨by rw [cn2]; exact Nat.min_le_right _ _, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [cn2]; unfold each most; omega
  · rw [k 3 (by decide), r3]; decide
  · rw [k 11 (by decide), r11, st]; simp [State.look, fresh]
  · rw [k 0 (by decide), r0, show (state m2).size = (m2.read 9).toNat from rfl,
      k 9 (by decide), r9, ez]
    by_cases h : size' = 0
    · simp [h, z0.mpr h]
    · have ne : size ≠ 0 := fun x => h (z0.mp x)
      simp [h, ne]
  · rw [cn] at r; unfold each at r; unfold most; omega

/-- What was done with a queue so far. -/
structure Life where
  /-- How it began. -/
  begun : Begin
  /-- The calls since. -/
  asked : List Ask

/-- The words after all the calls. -/
def Life.now (l : Life) (c : Sizes) : Mem c.words := l.asked.foldl Ask.run (l.begun.now c)

/-- The state that they should lead to. -/
def Life.leads (l : Life) (room : Nat) : State :=
  l.asked.foldl (fun s a => (a.step s).1) (l.begun.leads room)

theorem asked_right (l : List Ask) : ∀ {m : Mem w} {s : State}, Fine m → state m = s →
    Fine (l.foldl Ask.run m) ∧ state (l.foldl Ask.run m) = l.foldl (fun s a => (a.step s).1) s := by
  induction l with
  | nil => exact fun f h => ⟨f, h⟩
  | cons a l ih =>
    rintro m s f rfl
    exact ih (a.did f).fine (congrArg Prod.fst (a.did f).right)

theorem Life.right (l : Life) (c : Sizes) :
    Fine (l.now c) ∧ state (l.now c) = l.leads (places c.words) :=
  asked_right _ (start_did ..).2.1 (start_did ..).1

/-- The two linked calls that use a queue: one more of them after a whole life. The answer has
the state, what the call says, and where the next completion will be. -/
noncomputable def caller : LeanBoot.Core Sizes (Life × Ask) (State × Answer × Nat) where
  specification c x :=
    let done := x.2.step (x.1.leads (places c.words))
    (done.1, done.2, done.1.look)
  running c x :=
    let m := x.2.run (x.1.now c)
    (state m, x.2.reads m, (m.read 11).toNat)
  rounds c x := (x.2.run (x.1.now c)).rounds - (x.1.now c).rounds
  budget _ := most

/-- The linked call `lean_boot_queue_start`. The answer also says whether the queue can be
used, and where the first completion will be. -/
noncomputable def starter : LeanBoot.Core Sizes Begin (State × Bool × Nat) where
  specification c b :=
    let s := b.leads (places c.words)
    (s, s.size ≠ 0, s.look)
  running c b := (state (b.now c), (b.now c).read 0 = 0, ((b.now c).read 11).toNat)
  rounds c b := (b.now c).rounds
  budget _ := most

theorem caller_kept : caller.Promise where
  equal c x := by
    have r := x.1.right c
    have d := x.2.did r.1
    have := d.right
    rw [r.2] at this
    simp only [caller]
    rw [← this, d.fine.look]
  bounded c x := by
    have := (x.2.did (x.1.right c).1).rounds
    simp only [caller]; omega

theorem starter_kept : starter.Promise where
  equal c b := by
    obtain ⟨s, f, u, -⟩ := start_did (c.mem b.earlier) b.offered b.first b.length
    have l := f.look
    rw [s] at l u
    simp only [starter, Begin.now, Begin.leads, s, l]
    congr 2
    exact decide_eq_decide.mpr u
  bounded c b := by
    have := (start_did (c.mem b.earlier) b.offered b.first b.length).2.2.2
    exact Nat.le_trans this (Nat.le_of_eq (Nat.zero_add _))

/-! ## The core as a machine -/

/-- A request that words can hold. The core's Rust face can make no other. -/
def Fits (buffers : List Span) (writable : Nat) : Prop :=
  buffers.length ≤ each ∧ (∀ b ∈ buffers, b.start < 2 ^ 64 ∧ b.length < 2 ^ 64) ∧
    writable < 2 ^ 64

instance (buffers : List Span) (writable : Nat) : Decidable (Fits buffers writable) := by
  unfold Fits; infer_instance

/-- A request in words. -/
def words (buffers : List Span) (writable : Nat) : Ask :=
  let b := fun i : Nat => buffers[i]?.getD ⟨0, 0⟩
  .submit (.ofNat buffers.length) (.ofNat (b 0).start) (.ofNat (b 0).length) (.ofNat (b 1).start)
    (.ofNat (b 1).length) (.ofNat (b 2).start) (.ofNat (b 2).length) (.ofNat writable)

theorem words_step {buffers : List Span} {writable : Nat} (h : Fits buffers writable)
    (s : State) : (words buffers writable).step s = Spec.Virtqueue.submit s buffers writable := by
  have e : ∀ n : Nat, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n h => by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h
  obtain ⟨l, a, b⟩ := h
  simp only [words, Ask.step, e _ b]
  congr 1
  unfold each at l
  match buffers, l with
  | [], _ => rfl
  | [x], _ =>
    have := a x (by simp)
    simp [list, e _ this.1, e _ this.2]
  | [x, y], _ =>
    have := a x (by simp)
    have := a y (by simp)
    simp [list, e _ (a x (by simp)).1, e _ (a x (by simp)).2, e _ this.1, e _ this.2]
  | [x, y, z], _ =>
    simp [list, e _ (a x (by simp)).1, e _ (a x (by simp)).2, e _ (a y (by simp)).1,
      e _ (a y (by simp)).2, e _ (a z (by simp)).1, e _ (a z (by simp)).2]

/-- What the specification allows fits. -/
theorem allowed_fits {m : Mem w} {buffers : List Span} {writable : Nat}
    (h : Spec.Virtqueue.allowed (state m).pool buffers writable = true) :
    Fits buffers writable := by
  obtain ⟨-, tot, -⟩ := allowed_facts h
  simp only [Spec.Virtqueue.allowed, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨-, len, all, -, k, -, e⟩ := h
  refine ⟨len, fun b hb => ?_, ?_⟩
  · have := all b hb
    simp only [Spec.Virtqueue.inPool, decide_eq_true_eq] at this
    simp only [state] at this
    have := (m.read 6).toNat_lt
    have := (m.read 7).toNat_lt
    omega
  · have := congrArg total (List.take_append_drop k buffers)
    simp only [total, List.map_append, List.sum_append_nat] at this
    unfold total at e tot; omega

/-- The queue that runs, in the words themselves. It starts with the linked call, and each step
is a linked call. There is nothing to run for a request that no words can hold. -/
noncomputable def queue (c : Sizes) : Machine where
  State := Mem c.words
  start pool m := pool.start < 2 ^ 64 ∧ pool.length < 2 ^ 64 ∧ ∃ earlier offered,
    m = start c.words offered (.ofNat pool.start) (.ofNat pool.length) (c.mem earlier)
  submit m buffers writable :=
    if Fits buffers writable then
      let m' := (words buffers writable).run m
      (m', ((words buffers writable).reads m').request buffers writable)
    else (m, none)
  receive m c :=
    let m' := (Ask.receive c).run m
    (m', ((Ask.receive c).reads m').completion)
  pending m := (state m).pending
  next m := (state m).next

theorem queue_submit (c : Sizes) {m : Mem c.words} (f : Fine m) (buffers : List Span)
    (writable : Nat) :
    let r := (queue c).submit m buffers writable
    let r' := (model (places c.words)).submit (state m) buffers writable
    Fine r.1 ∧ state r.1 = r'.1 ∧ r.2 = r'.2 := by
  intro r r'
  by_cases h : Fits buffers writable
  · have d := (words buffers writable).did f
    have e := d.right
    rw [words_step h] at e
    have hr : r = ((words buffers writable).run m,
        ((words buffers writable).reads ((words buffers writable).run m)).request buffers
          writable) := ite_eq_left h
    rw [hr]
    exact ⟨d.fine, congrArg Prod.fst e,
      congrArg (fun x : State × Answer => x.2.request buffers writable) e⟩
  · have hr : r = (m, none) := ite_eq_right h
    rw [hr]
    rcases Spec.Virtqueue.submit_did (state m) buffers writable with ⟨a, b⟩ | ⟨a, -⟩
    · exact ⟨f, a.symm, b.symm⟩
    · exact absurd (allowed_fits a) h

theorem queue_receive (c : Sizes) {m : Mem c.words} (f : Fine m) (claim : Claim) :
    let r := (queue c).receive m claim
    let r' := (model (places c.words)).receive (state m) claim
    Fine r.1 ∧ state r.1 = r'.1 ∧ r.2 = r'.2 := by
  have d := (Ask.receive claim).did f
  exact ⟨d.fine, congrArg Prod.fst d.right,
    congrArg (fun x : State × Answer => x.2.completion) d.right⟩

theorem queue_reach (c : Sizes) {pool : Span} {m : Mem c.words}
    (h : Reachable ((queue c).start pool) (queue c).step m) :
    Fine m ∧ Reachable ((model (places c.words)).start pool) (model (places c.words)).step
      (state m) := by
  induction h with
  | start e =>
    obtain ⟨a, b, earlier, offered, rfl⟩ := e
    have := start_did (c.mem earlier) offered (.ofNat pool.start) (.ofNat pool.length)
    refine ⟨this.2.1, .start ⟨offered.toNat, ?_⟩⟩
    rw [this.1, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]
  | step use _ ih =>
    rcases use with ⟨buffers, writable⟩ | claim
    · obtain ⟨f, e, -⟩ := queue_submit c ih.1 buffers writable
      refine ⟨f, ?_⟩
      have := Reachable.step (.inl (buffers, writable)) ih.2
      exact (congrArg (Reachable _ _) e).mpr this
    · obtain ⟨f, e, -⟩ := queue_receive c ih.1 claim
      refine ⟨f, ?_⟩
      have := Reachable.step (.inr claim) ih.2
      exact (congrArg (Reachable _ _) e).mpr this

theorem queue_kept (c : Sizes) : LeanBoot.Virtqueue.Promise (queue c) := by
  have k := model_kept (places c.words)
  exact {
    starts_empty := fun pool m h =>
      k.starts_empty pool (state m) (by
        obtain ⟨a, b, earlier, offered, rfl⟩ := h
        refine ⟨offered.toNat, ?_⟩
        rw [(start_did ..).1, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt a,
          Nat.mod_eq_of_lt b])
    accepts_own_once := fun pool m claim ticket length r h => by
      obtain ⟨f, r⟩ := queue_reach c r
      obtain ⟨-, e, a⟩ := queue_receive c f claim
      rw [a] at h
      obtain ⟨q, hq, t, l, p⟩ := k.accepts_own_once pool _ claim ticket length r h
      exact ⟨q, hq, t, l, (congrArg State.pending e).trans p⟩
    refused_unchanged := fun pool m r => by
      obtain ⟨f, r⟩ := queue_reach c r
      have := k.refused_unchanged pool _ r
      refine ⟨fun claim h => ?_, fun buffers writable h => ?_⟩
      · obtain ⟨-, e, a⟩ := queue_receive c f claim
        exact (congrArg State.pending e).trans (this.1 claim (a ▸ h))
      · obtain ⟨-, e, a⟩ := queue_submit c f buffers writable
        exact (congrArg State.pending e).trans (this.2 buffers writable (a ▸ h))
    submits := fun pool m buffers writable q r h => by
      obtain ⟨f, r⟩ := queue_reach c r
      obtain ⟨-, e, a⟩ := queue_submit c f buffers writable
      obtain ⟨b, l, t, o, n, p⟩ := k.submits pool _ buffers writable q r (a ▸ h)
      exact ⟨b, l, t, o, Nat.lt_of_lt_of_eq n (congrArg State.next e.symm),
        (List.Perm.of_eq (congrArg State.pending e)).trans p⟩
    tickets_differ := fun pool m r => by
      obtain ⟨f, r⟩ := queue_reach c r
      have := k.tickets_differ pool _ r
      refine ⟨this.1, this.2.1, fun use => ?_⟩
      have u := this.2.2 use
      rcases use with ⟨buffers, writable⟩ | claim
      · obtain ⟨-, e, -⟩ := queue_submit c f buffers writable
        exact Nat.le_trans u (Nat.le_of_eq (congrArg State.next e.symm))
      · obtain ⟨-, e, -⟩ := queue_receive c f claim
        exact Nat.le_trans u (Nat.le_of_eq (congrArg State.next e.symm))
    buffers_in_pool := fun pool m r => k.buffers_in_pool pool _ (queue_reach c r).2 }

/-- The size that the firmware uses. -/
def Sizes.firmware : Sizes := ⟨UInt64.ofNat (32 + 8 * most), by decide⟩

end LeanBoot.Core.Virtqueue
