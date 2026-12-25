-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.MemoryMap.Loops
import LeanBoot.Refinement.MemoryMap.Changes

/-!
# Memory map: the core changes the map as the specification does

`Answers m x` says that the words show a new state and a reply. `change_shows` proves it of
the one function through which every call but `ExitBootServices` changes the map.
-/

namespace LeanBoot.Core.MemoryMap

open LeanBoot.MemoryMap LeanBoot.Spec.MemoryMap
open Mem (word put)
open Rows

variable {w : UInt64} {m : Mem w} {s : State}

/-! ## Replies -/

/-- The core's status for a refusal. -/
def status : Refusal → UInt64
  | .invalidParameter => 1
  | .outOfResources => 2
  | .notFound => 3
  | .ended => 4

/-- Words 0 and 1 show this reply. No block is at address 0, which shows that there is
none. -/
def Replies (m : Mem w) : Reply → Prop
  | .done => m.read 0 = 0 ∧ m.read 1 = 0
  | .block a => m.read 0 = 0 ∧ (m.read 1).toNat = a ∧ a ≠ 0
  | .refused why => m.read 0 = status why

/-- What a call left in the words, and how many rounds its loops made. -/
structure Answers (m m' : Mem w) (rounds : Nat) (x : State × Reply) : Prop where
  /-- The state. -/
  holds : Holds m' x.1
  /-- The reply. -/
  replies : Replies m' x.2
  /-- The rounds. -/
  rounds : m'.rounds ≤ m.rounds + rounds

/-- Refusing changes only word 0. -/
theorem refuse (hh : Holds m s) (why : Refusal) (v : UInt64) (hv : v = status why)
    {m0 : Mem w} {n : Nat} (r : m.rounds ≤ m0.rounds + n) :
    Answers m0 (put m 0 v) n (s, .refused why) :=
  ⟨hh.put 0 v (by decide) (by decide), by simp [Replies, hv], r⟩

/-- Doing nothing changes only words 0 and 1. -/
theorem nothing (hh : Holds m s) (h1 : m.read 1 = 0)
    {m0 : Mem w} {n : Nat} (r : m.rounds ≤ m0.rounds + n) :
    Answers m0 (put m 0 0) n (s, .done) :=
  ⟨hh.put 0 0 (by decide) (by decide), by simp [Replies, h1], r⟩

/-! ## The end of a change -/

theorem neat_prefix {a b : List Run} (h : Neat (a ++ b)) : Neat a := by
  induction a with
  | nil => trivial
  | cons x a ih =>
    cases a with
    | nil => trivial
    | cons y a => exact ⟨h.1, ih h.2⟩

theorem sub_one {i : UInt64} {k : Nat} (h : i.toNat = k) :
    (if i = 0 then 0 else i - 1).toNat = k - 1 := by
  split
  next e => subst e; simp at h; subst h; rfl
  next e =>
    have : i.toNat ≠ 0 := fun x => e (UInt64.toNat_inj.mp x)
    rw [pred_toNat (k := k - 1) (by omega)]

theorem finish_did {pre l : List Run} {i n address : UInt64} (hl : Lays m 0 (pre ++ l))
    (hn : n.toNat = (pre ++ l).length) (hi : i.toNat = pre.length) (ne : l ≠ [])
    (fits : (pre ++ l).length ≤ room w) (sound : ∀ r ∈ pre ++ l, Sound r) (neat : Neat pre)
    (hk : (m.read 3).toNat = s.key) (h1 : s.key + 1 < 2 ^ 64)
    (he : m.read 4 = if s.ended then 1 else 0) :
    Holds (finish m i n address) { s with runs := tidy (pre ++ l), key := s.key + 1 } ∧
      (finish m i n address).read 0 = 0 ∧ (finish m i n address).read 1 = address ∧
      (finish m i n address).rounds ≤ m.rounds + (pre ++ l).length := by
  have hi := sub_one hi
  -- Joining starts at the run before the change.
  obtain ⟨p, a, l', e, hp, hn'⟩ : ∃ p a l', pre ++ l = p ++ a :: l' ∧ p.length = pre.length - 1 ∧
      Neat (p ++ [a]) := by
    cases l with
    | nil => exact absurd rfl ne
    | cons b l =>
      rcases List.eq_nil_or_concat pre with rfl | ⟨p, a, rfl⟩
      · exact ⟨[], b, l, rfl, rfl, trivial⟩
      · exact ⟨p, a, b :: l, by simp, by simp, by simpa using neat⟩
  rw [e] at hl hn fits sound ⊢
  rw [tidy_append hn']
  have j := join_did (m := put m 2 n) (k := if i = 0 then 0 else i - 1) (pre := p) (l := l') (a := a)
    (by simpa using hn) (hl.put _ _ _) (by rw [hi, hp]) fits
    fun r hr => sound r (List.mem_append_right _ hr)
  unfold finish
  generalize join (if i = 0 then 0 else i - 1) (put m 2 n) = m' at j
  obtain ⟨j1, j2, j3, j4⟩ := j
  have k3 : m'.read 3 = m.read 3 := by rw [j1 3 (by decide) (by decide) (by decide)]; simp
  have k4 : m'.read 4 = m.read 4 := by rw [j1 4 (by decide) (by decide) (by decide)]; simp
  refine ⟨⟨by simpa using j2, ?_, by simpa [k4] using he, ((j3.put _ _ _).put _ _ _).put _ _ _⟩,
    by simp, by simp, ?_⟩
  · simp [k3, hk]; omega
  · simp only [Mem.rounds_put] at *
    simp only [List.length_append, List.length_cons]; omega

/-! ## Replacing part of a run -/

theorem before_length (r new : Run) :
    (before r new).length = if new.first = r.first then 0 else 1 := by
  unfold before; split <;> rfl

theorem after_length (r new : Run) :
    (after r new).length = if new.stop = r.stop then 0 else 1 := by
  unfold after; split <;> rfl

/-- The words of a run. -/
structure Is (r : Run) (first count tag asked : UInt64) : Prop where
  /-- Its first page. -/
  first : first.toNat = r.first
  /-- Its length. -/
  count : count.toNat = r.count
  /-- Its owner and kind. -/
  tag : tag.toNat = field r 2
  /-- What was asked for. -/
  asked : asked.toNat = r.asked

theorem change_shows (g : Good (room w) s) (hh : Holds m s) {pre post : List Run} {r new : Run}
    (e : s.runs = pre ++ r :: post) {i first count tag asked address : UInt64}
    (hi : i.toNat = pre.length) (hw : Within r new) (hn : Sound new)
    (hr : r.kind.isRuntime = true → new.first = r.first ∧ new.stop = r.stop)
    (his : Is new first count tag asked) {reply : Reply}
    (ha : reply = .done ∧ address = 0 ∨ reply = .block address.toNat ∧ address.toNat ≠ 0) :
    Answers m (change m i first count tag asked address) (2 * room w)
      (s.change (room w) pre.length r new reply) := by
  have lt := room_lt w
  have hs := g.sound
  have fits := g.fits
  have hl := hh.lays
  have hc := hh.count
  have sr := hs r (by rw [e]; simp)
  have hs' := replaced_sound (pre := pre) (post := post) (by rw [← e]; exact hs) hn hw hr
  have take_ : s.runs.take pre.length = pre := by rw [e]; simp
  have drop_ : s.runs.drop (pre.length + 1) = post := by rw [e, ← List.drop_drop]; simp
  rw [e] at hc hl fits
  have neat : Neat pre := neat_prefix (b := r :: post) (e ▸ g.neat)
  simp only [List.length_append, List.length_cons] at hc fits
  rw [Lays.append, Lays.cons, Nat.zero_add] at hl
  obtain ⟨l0, ar, l1⟩ := hl
  have c0 : i < slots w := by rw [slot_lt m]; omega
  rw [← hi] at ar
  have x0 := part_eq (k := 0) c0 (by decide) ar
  have x1 := part_eq (k := 1) c0 (by decide) ar
  have x2 := part_eq (k := 2) c0 (by decide) ar
  have x3 := part_eq (k := 3) c0 (by decide) ar
  have low := sr.low
  have small : pageLimit = 4503599627370496 := rfl
  obtain ⟨w1, w2, -⟩ := hw
  have nf := hn.full
  obtain ⟨n0, n1, n2, n3⟩ := his
  have lb := before_length r new
  have la : (after r new).length =
      if new.first + new.count = r.first + r.count then 0 else 1 := after_length r new
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, field] at x0 x1 x3
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at x2
  unfold change
  rw [dite_eq_left c0]
  dsimp only
  generalize part m i 0 c0 = f at *
  generalize part m i 1 c0 = c at *
  generalize part m i 2 c0 = t at *
  generalize part m i 3 c0 = a at *
  simp only [Run.stop, small] at low w2
  have hstop : (f + c).toNat = r.first + r.count := by rw [UInt64.toNat_add, x0, x1]; omega
  have nstop : (first + count).toNat = new.first + new.count := by
    rw [UInt64.toNat_add, n0, n1]; omega
  -- One more run on each side where something is left.
  have hL : (if first = f then (0 : UInt64) else 1).toNat = (before r new).length := by
    rw [lb]
    by_cases y : new.first = r.first
    · rw [ite_eq_left y, ite_eq_left (UInt64.toNat_inj.mp (by omega))]; rfl
    · rw [ite_eq_right y, ite_eq_right fun z => y (by rw [← n0, ← x0, z])]; rfl
  have hR : (if first + count = f + c then (0 : UInt64) else 1).toNat = (after r new).length := by
    rw [la]
    by_cases y : new.first + new.count = r.first + r.count
    · rw [ite_eq_left y, ite_eq_left (UInt64.toNat_inj.mp (by omega))]; rfl
    · rw [ite_eq_right y, ite_eq_right fun z => y (by rw [← nstop, ← hstop, z])]; rfl
  have bl : (before r new).length ≤ 1 := by rw [lb]; split <;> omega
  have al : (after r new).length ≤ 1 := by rw [la]; split <;> omega
  generalize (if first = f then (0 : UInt64) else 1) = L at *
  generalize (if first + count = f + c then (0 : UInt64) else 1) = R at *
  have nLR : (word m 2 + L + R).toNat =
      pre.length + (post.length + 1) + (before r new).length + (after r new).length := by
    rw [Mem.word_eq]
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hc, hL, hR]
    omega
  have iL : (i + L).toNat = pre.length + (before r new).length := by
    rw [UInt64.toNat_add, hi, hL]; omega
  have iLR : (i + L + R).toNat = pre.length + (before r new).length + (after r new).length := by
    rw [UInt64.toNat_add, iL, hR]; omega
  have LR : (L + R).toNat = (before r new).length + (after r new).length := by
    rw [UInt64.toNat_add, hL, hR]; omega
  have hkey := hh.key
  have cond : (word m 2 + L + R ≤ slots w ∧ word m 3 ≠ 18446744073709551615 ∧ i + L < slots w ∧
      i + L + R < slots w) ↔ s.key + 1 < 2 ^ 64 ∧
      s.runs.length + (before r new).length + (after r new).length ≤ room w := by
    rw [UInt64.le_iff_toNat_le, slot_lt m, slot_lt m, nLR, iL, iLR, slots_eq m, Mem.word_eq, ne_eq,
      ← UInt64.toNat_inj, e]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hkey, List.length_append,
      List.length_cons]
    have := g.key
    omega
  unfold State.change replaceRun
  dsimp only
  by_cases ok : s.key + 1 < 2 ^ 64 ∧
      s.runs.length + (before r new).length + (after r new).length ≤ room w
  case neg =>
    rw [ite_eq_right ok, dite_eq_right fun x => ok (cond.mp x)]
    exact refuse hh .outOfResources 2 rfl (by omega)
  rw [ite_eq_left ok, dite_eq_left (cond.mpr ok), take_, drop_, ← replaced]
  have room_ := ok.2
  rw [e] at room_
  simp only [List.length_append, List.length_cons] at room_
  have c1 : i + L < slots w := by rw [slot_lt m, iL]; omega
  have c2 : i + L + R < slots w := by rw [slot_lt m, iLR]; omega
  -- Room for what is left of the run.
  obtain ⟨m1, em1, k1, p1, q1, s1, r1⟩ : ∃ m1 : Mem w,
      (if L + R = 0 then m else gap (i + 1) (L + R) m) = m1 ∧ (∀ j < 32, m1.read j = m.read j) ∧
      Lays m1 0 pre ∧ At m1 i.toNat r ∧
      Lays m1 (pre.length + 1 + ((before r new).length + (after r new).length)) post ∧
      m1.rounds ≤ m.rounds + post.length := by
    refine ⟨_, rfl, ?_⟩
    split
    next z =>
      have : (before r new).length + (after r new).length = 0 := by rw [← LR, z]; rfl
      rw [this]
      exact ⟨fun _ _ => rfl, l0, ar, l1, by omega⟩
    next z =>
      have nz : (L + R).toNat ≠ 0 := fun x => z (UInt64.toNat_inj.mp x)
      have gd := gap_did (m := m) (pre := pre ++ [r]) (post := post) (i := i + 1) (up := L + R)
        (by rw [hc]; simp) (by rw [Lays.append, Lays.append, Lays.cons]
                               refine ⟨⟨l0, by rw [Nat.zero_add, ← hi]; exact ar, Lays.nil⟩, ?_⟩
                               simpa using l1)
        (by rw [UInt64.toNat_add, hi]; simp; omega) (by omega)
        (by rw [LR]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      obtain ⟨g1, g2, g3, g4⟩ := gd
      rw [Lays.append, Lays.cons, Nat.zero_add, ← hi] at g2
      refine ⟨g1, g2.1, g2.2.1, ?_, g4⟩
      rw [LR, List.length_append] at g3; exact g3
  rw [em1]
  -- What is left before the new run.
  obtain ⟨m2, em2, k2, p2, b2, s2, r2⟩ : ∃ m2 : Mem w,
      (if L = 0 then m1 else setPart m1 i 1 (first - f) c0) = m2 ∧
      (∀ j < 32, m2.read j = m.read j) ∧ Lays m2 0 pre ∧ Lays m2 pre.length (before r new) ∧
      Lays m2 (pre.length + 1 + ((before r new).length + (after r new).length)) post ∧
      m2.rounds ≤ m.rounds + post.length := by
    refine ⟨_, rfl, ?_⟩
    split
    next z =>
      have : (before r new).length = 0 := by rw [← hL, z]; rfl
      exact ⟨k1, p1, by rw [List.length_eq_zero_iff.mp this]; exact Lays.nil, s1, r1⟩
    next z =>
      have nz : new.first ≠ r.first := fun x => by
        rw [lb, ite_eq_left x] at hL; exact z (UInt64.toNat_inj.mp hL)
      refine ⟨fun j hj => ?_, p1.setCount (.inr (by omega)), ?_, s1.setCount (.inl (by omega)), r1⟩
      · rw [setCount_read, ite_eq_right (by omega)]; exact k1 j hj
      · unfold before
        rw [ite_eq_right nz, Lays.cons]
        refine ⟨?_, Lays.nil⟩
        have := setCount_at (h := c0) (v := first - f) q1
        have sub : (first - f).toNat = new.first - r.first := by
          have := first.toNat_lt
          rw [UInt64.toNat_sub, n0, x0]; omega
        rwa [sub, hi] at this
  rw [em2]
  -- What is left after it.
  obtain ⟨m3, em3, k3, p3, b3, a3, s3, r3⟩ : ∃ m3 : Mem w,
      (if R = 0 then m2 else
        write m2 (i + L + R) (first + count) (f + c - (first + count)) t a c2) = m3 ∧
      (∀ j < 32, m3.read j = m.read j) ∧ Lays m3 0 pre ∧ Lays m3 pre.length (before r new) ∧
      Lays m3 (pre.length + (before r new).length + 1) (after r new) ∧
      Lays m3 (pre.length + 1 + ((before r new).length + (after r new).length)) post ∧
      m3.rounds ≤ m.rounds + post.length := by
    refine ⟨_, rfl, ?_⟩
    split
    next z =>
      have : (after r new).length = 0 := by rw [← hR, z]; rfl
      exact ⟨k2, p2, b2, by rw [List.length_eq_zero_iff.mp this]; exact Lays.nil, s2, r2⟩
    next z =>
      have nz : ¬ new.first + new.count = r.first + r.count := fun x => by
        rw [la, ite_eq_left x] at hR; exact z (UInt64.toNat_inj.mp hR)
      have one : (after r new).length = 1 := by rw [la, ite_eq_right nz]
      refine ⟨fun j hj => (write_low hj).trans (k2 j hj), p2.write (.inr (by omega)),
        b2.write (.inr (by omega)), ?_, s2.write (.inl (by omega)), r2⟩
      have at_ : pre.length + (before r new).length + 1 = (i + L + R).toNat := by rw [iLR, one]
      rw [at_]
      unfold after
      rw [ite_eq_right (show ¬ new.stop = r.stop from nz), Lays.cons]
      simp only [Run.stop]
      refine ⟨write_at nstop ?_ x2 x3, Lays.nil⟩
      rw [UInt64.toNat_sub, hstop, nstop]; simp only; omega
  rw [em3]
  -- The new run itself.
  have l4 : Lays (write m3 (i + L) first count tag asked c1) 0 (pre ++
      ((before r new ++ new :: after r new) ++ post)) := by
    rw [Lays.append, Lays.append, Lays.append, Lays.cons]
    simp only [Nat.zero_add, List.length_append, List.length_cons]
    refine ⟨p3.write (.inr (by omega)), ⟨b3.write (.inr (by omega)), ?_, ?_⟩, ?_⟩
    · rw [← iL]; exact write_at n0 n1 n2 n3
    · exact a3.write (.inl (by omega))
    · have := s3.write (h := c1) (first := first) (count := count) (tag := tag) (asked := asked)
        (.inl (by omega))
      rwa [show pre.length + 1 + ((before r new).length + (after r new).length) =
        pre.length + ((before r new).length + ((after r new).length + 1)) by omega] at this
  have len : (pre ++ ((before r new ++ new :: after r new) ++ post)).length =
      pre.length + (post.length + 1) + (before r new).length + (after r new).length := by
    simp only [List.length_append, List.length_cons]; omega
  have fd := finish_did (s := s) (address := address) (n := word m 2 + L + R) l4
    (by rw [nLR, len]) hi (by simp) (by rw [len]; omega)
    (by rw [← List.append_assoc]; exact hs') neat
    (by rw [write_low (by decide), k3 3 (by decide)]; exact hkey) ok.1
    (by rw [write_low (by decide), k3 4 (by decide)]; exact hh.ended)
  obtain ⟨f1, f2, f3, f4⟩ := fd
  rw [← List.append_assoc] at f1
  refine ⟨f1, ?_, ?_⟩
  · rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, nz⟩
    · exact ⟨f2, f3⟩
    · exact ⟨f2, by rw [f3], nz⟩
  · rw [len, write_rounds] at f4; omega

end LeanBoot.Core.MemoryMap
