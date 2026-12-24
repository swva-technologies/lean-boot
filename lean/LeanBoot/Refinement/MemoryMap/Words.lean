-- SPDX-License-Identifier: MIT
import LeanBoot.Core.MemoryMap
import LeanBoot.Refinement.MemoryMap.Runs

/-!
# Memory map: the words that hold it

`Lays m i rs` says that the runs `rs` lie in the words from place `i` on, and `Holds m s`
that the words are state `s`. Below is what writing one run changes.
-/

namespace LeanBoot.Core.MemoryMap

open LeanBoot.MemoryMap LeanBoot.Spec.MemoryMap
open Mem (word put)

variable {w : UInt64} {m : Mem w}

/-! ## A run as numbers -/

/-- UEFI's number for a kind of memory. -/
def number : Kind → Nat
  | .reserved => 0
  | .loaderCode => 1
  | .loaderData => 2
  | .bootCode => 3
  | .bootData => 4
  | .runtimeCode => 5
  | .runtimeData => 6
  | .free => 7
  | .acpiReclaim => 9
  | .acpiNvs => 10
  | .custom n => n

/-- The core's number for an owner. -/
def ownerNumber : Owner → Nat
  | .free => 0
  | .own => 1
  | .pages => 2
  | .block => 3

/-- The number in word `k` of a run. -/
def field (r : Run) : Nat → Nat
  | 0 => r.first
  | 1 => r.count
  | 2 => 4294967296 * ownerNumber r.owner + number r.kind
  | _ => r.asked

/-- Free memory, or a kind that a program may ask for. -/
def Named (k : Kind) : Prop := k = .free ∨ Spec.MemoryMap.askable k = true

theorem number_lt {k : Kind} (h : Named k) : number k < 4294967296 := by
  cases k with
  | custom n =>
    rcases h with h | h
    · cases h
    · simp only [Spec.MemoryMap.askable, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [number]; omega
  | _ => simp [number]

theorem number_inj {k k' : Kind} (h : Named k) (h' : Named k') (e : number k = number k') :
    k = k' := by
  have big : ∀ n, Named (.custom n) → 0x70000000 ≤ n := by
    rintro n (h | h)
    · cases h
    · simp only [Spec.MemoryMap.askable, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  cases k <;> cases k' <;> simp only [number] at e <;>
    first | rfl | (exact absurd e (by decide)) | (rw [e]) | skip
  all_goals first
    | (have := big _ h; omega)
    | (have := big _ h'; omega)

theorem ownerNumber_lt (o : Owner) : ownerNumber o < 4 := by cases o <;> decide

theorem ownerNumber_inj {o o' : Owner} (e : ownerNumber o = ownerNumber o') : o = o' := by
  cases o <;> cases o' <;> first | rfl | cases e

/-- The tags of two runs are equal just if their kinds and owners are. -/
theorem tag_inj {r r' : Run} (h : Named r.kind) (h' : Named r'.kind) :
    field r 2 = field r' 2 ↔ r.kind = r'.kind ∧ r.owner = r'.owner := by
  have := number_lt h
  have := number_lt h'
  constructor
  · intro e
    simp only [field] at e
    exact ⟨number_inj h h' (by omega), ownerNumber_inj (by omega)⟩
  · rintro ⟨e, e'⟩; simp only [field, e, e']

/-! ## Places -/

/-- How many runs there is room for. -/
def room (w : UInt64) : Nat := (w.toNat - 32) / 4

theorem slots_eq (m : Mem w) : (slots w).toNat = room w := by
  have := m.room
  have := w.toNat_lt
  simp only [slots, room, UInt64.toNat_div, UInt64.toNat_sub, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  omega

theorem room_lt (w : UInt64) : room w < 2 ^ 62 := by
  have := w.toNat_lt
  unfold room; omega

theorem slot_lt (m : Mem w) (i : UInt64) : i < slots w ↔ i.toNat < room w := by
  rw [UInt64.lt_iff_toNat_lt, slots_eq m]

/-- Run `r` is at place `i`. -/
def At (m : Mem w) (i : Nat) (r : Run) : Prop :=
  ∀ k < 4, (m.read (32 + 4 * i + k)).toNat = field r k

/-- The runs lie from place `i` on. -/
def Lays (m : Mem w) (i : Nat) (rs : List Run) : Prop :=
  ∀ j, ∀ h : j < rs.length, At m (i + j) rs[j]

/-- The words are this state. -/
structure Holds (m : Mem w) (s : State) : Prop where
  /-- Word 2 counts the runs. -/
  count : (m.read 2).toNat = s.runs.length
  /-- Word 3 is the key. -/
  key : (m.read 3).toNat = s.key
  /-- Word 4 says whether boot services have ended. -/
  ended : m.read 4 = if s.ended then 1 else 0
  /-- The runs are in their places. -/
  lays : Lays m 0 s.runs

theorem index_eq (m : Mem w) {i k : UInt64} (h : i < slots w) (hk : k.toNat < 4) :
    (32 + i * 4 + k).toNat = 32 + 4 * i.toNat + k.toNat := by
  rw [slot_lt m] at h
  have := w.toNat_lt
  unfold room at h
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem part_eq {i k : UInt64} {r : Run} (h : i < slots w) (hk : k.toNat < 4)
    (a : At m i.toNat r) : (part m i k h hk).toNat = field r k.toNat := by
  unfold part
  rw [Mem.get_eq, index_eq m h hk]; exact a _ hk

section write

variable {i first count tag asked : UInt64} {h : i < slots w}

theorem write_read (j : Nat) : (write m i first count tag asked h).read j =
    if j = 32 + 4 * i.toNat then first else if j = 32 + 4 * i.toNat + 1 then count
    else if j = 32 + 4 * i.toNat + 2 then tag else if j = 32 + 4 * i.toNat + 3 then asked
    else m.read j := by
  have e0 := index_eq m (k := 0) h (by decide)
  have e1 := index_eq m (k := 1) h (by decide)
  have e2 := index_eq m (k := 2) h (by decide)
  have e3 := index_eq m (k := 3) h (by decide)
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.add_zero] at e0 e1 e2 e3
  simp only [write, setPart, Mem.read_set, e0, e1, e2, e3]
  repeat' split
  all_goals first | rfl | omega

theorem write_low {j : Nat} (hj : j < 32) :
    (write m i first count tag asked h).read j = m.read j := by
  rw [write_read, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem write_at {r : Run} (h0 : first.toNat = r.first) (h1 : count.toNat = r.count)
    (h2 : tag.toNat = field r 2) (h3 : asked.toNat = r.asked) :
    At (write m i first count tag asked h) i.toNat r := by
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [write_read, h0, h1, h2, h3, field]

theorem write_other {j : Nat} {r : Run} (ne : j ≠ i.toNat) (a : At m j r) :
    At (write m i first count tag asked h) j r := by
  intro k hk
  rw [write_read, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  exact a k hk

@[simp] theorem write_rounds : (write m i first count tag asked h).rounds = m.rounds := rfl

theorem setCount_read (v : UInt64) (j : Nat) : (setPart m i 1 v h).read j =
    if j = 32 + 4 * i.toNat + 1 then v else m.read j := by
  have e1 := index_eq m (k := 1) h (by decide)
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at e1
  simp only [setPart, Mem.read_set, e1]

theorem setCount_at {v : UInt64} {r : Run} (a : At m i.toNat r) :
    At (setPart m i 1 v h) i.toNat { r with count := v.toNat } := by
  intro k hk
  rw [setCount_read]
  by_cases e : k = 1
  · subst e; simp [field]
  · rw [if_neg (by omega), a k hk]
    have : k = 0 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl <;> rfl

theorem setCount_other {v : UInt64} {j : Nat} {r : Run} (ne : j ≠ i.toNat) (a : At m j r) :
    At (setPart m i 1 v h) j r := by
  intro k hk; rw [setCount_read, if_neg (by omega)]; exact a k hk

end write

theorem At.put {i : Nat} {r : Run} (a : At m i r) (j v : UInt64) (hj : j.toNat < 32) :
    At (m.put j v hj) i r := fun k hk => by
  rw [Mem.read_put, if_neg (by omega)]; exact a k hk

theorem Lays.put {i : Nat} {rs : List Run} (l : Lays m i rs) (j v : UInt64) (hj : j.toNat < 32) :
    Lays (m.put j v hj) i rs := fun k hk => (l k hk).put j v hj

theorem Lays.cons {i : Nat} {r : Run} {rs : List Run} :
    Lays m i (r :: rs) ↔ At m i r ∧ Lays m (i + 1) rs := by
  constructor
  · intro l
    refine ⟨l 0 (by simp), fun j hj => ?_⟩
    have := l (j + 1) (by simpa using hj)
    rwa [show i + (j + 1) = i + 1 + j by omega] at this
  · rintro ⟨a, l⟩ j hj
    cases j with
    | zero => exact a
    | succ j =>
      have := l j (by simpa using hj)
      rwa [show i + 1 + j = i + (j + 1) by omega] at this

theorem Lays.nil {i : Nat} : Lays m i [] := fun j hj => absurd hj (by simp)

theorem Lays.append {rs rs' : List Run} : ∀ {i : Nat},
    Lays m i (rs ++ rs') ↔ Lays m i rs ∧ Lays m (i + rs.length) rs' := by
  induction rs with
  | nil => intro i; simp [Lays.nil]
  | cons r rs ih =>
    intro i
    rw [List.cons_append, Lays.cons, Lays.cons, ih, and_assoc, List.length_cons,
      show i + 1 + rs.length = i + (rs.length + 1) by omega]

/-- What writing at one place leaves alone. -/
theorem Lays.write {i : UInt64} {first count tag asked : UInt64} {h : i < slots w} {j : Nat}
    {rs : List Run} (l : Lays m j rs) (ne : i.toNat < j ∨ j + rs.length ≤ i.toNat) :
    Lays (write m i first count tag asked h) j rs :=
  fun k hk => write_other (by omega) (l k hk)

theorem Lays.setCount {i v : UInt64} {h : i < slots w} {j : Nat} {rs : List Run}
    (l : Lays m j rs) (ne : i.toNat < j ∨ j + rs.length ≤ i.toNat) :
    Lays (setPart m i 1 v h) j rs :=
  fun k hk => setCount_other (by omega) (l k hk)

/-- Only words of the state matter. -/
theorem Holds.put {s : State} (h : Holds m s) (j v : UInt64) (hj : j.toNat < 32)
    (ne : j.toNat ≠ 2 ∧ j.toNat ≠ 3 ∧ j.toNat ≠ 4) : Holds (m.put j v hj) s where
  count := by rw [Mem.read_put, if_neg (Ne.symm ne.1)]; exact h.count
  key := by rw [Mem.read_put, if_neg (Ne.symm ne.2.1)]; exact h.key
  ended := by rw [Mem.read_put, if_neg (Ne.symm ne.2.2)]; exact h.ended
  lays := h.lays.put j v hj

end LeanBoot.Core.MemoryMap
