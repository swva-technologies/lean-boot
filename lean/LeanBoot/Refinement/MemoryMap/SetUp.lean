-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.MemoryMap.Calls

/-!
# Memory map: the calls that set it up, and the one that reads it

`fresh`, `add` and `take` build the map that a guest starts with, and `entry` shows one
entry of it. Each does what its specification says.
-/

namespace LeanBoot.Core.MemoryMap

open LeanBoot.MemoryMap LeanBoot.Spec.MemoryMap
open Mem (word put)
open Rows

variable {w : UInt64} {m : Mem w} {s : State}

theorem fresh_shows (m : Mem w) : Answers m (fresh m) 0 (Spec.MemoryMap.fresh, .done) :=
  ⟨⟨by simp [fresh, Spec.MemoryMap.fresh], by simp [fresh, Spec.MemoryMap.fresh],
    by simp [fresh, Spec.MemoryMap.fresh], Lays.nil⟩, by simp [fresh, Replies], by simp [fresh]⟩

/-! ## Adding RAM -/

theorem addPages_shows (g : Good (room w) s) (hh : Holds m s) (h0 : m.read 1 = 0)
    {first stop : UInt64} {range : Span} (e1 : first.toNat = (inside range).start)
    (e2 : stop.toNat - first.toNat = (inside range).length) :
    Answers m (addPages m first stop) (3 * room w) (Spec.MemoryMap.add (room w) s range) := by
  have lt := room_lt w
  have small : pageLimit = 4503599627370496 := rfl
  unfold addPages Spec.MemoryMap.add
  dsimp only
  generalize inside range = pages at e1 e2 ⊢
  obtain ⟨page, count⟩ := pages
  dsimp only at e1 e2 ⊢
  by_cases c0 : count = 0
  · rw [ite_eq_left c0, ite_eq_left (UInt64.le_iff_toNat_le.mpr (by omega))]
    exact nothing hh h0 (by omega)
  rw [ite_eq_right c0, ite_eq_right fun x => c0 (by have := UInt64.le_iff_toNat_le.mp x; omega)]
  have e2' : stop.toNat = page + count := by omega
  have fits := g.fits
  have l := last_did (good := fun f _ _ _ => decide (f < first))
    (good' := fun r => decide (r.first < page)) hh fits
    (fun r hr f _ _ _ x _ _ _ => by simp only [UInt64.lt_iff_toNat_lt, x, e1])
  have hh' := l.holds hh
  have rd := l.rounds
  have f := l.found
  generalize last m _ = m' at l hh' rd f ⊢
  unfold insert
  dsimp only
  -- The place of the new run.
  obtain ⟨pre, post, el, hs, hi⟩ : ∃ pre post, s.runs = pre ++ post ∧
      slot s.runs page = pre.length ∧ (word m' 5).toNat = pre.length := by
    unfold slot
    cases e : Spec.MemoryMap.last (fun r => decide (r.first < page)) s.runs with
    | none =>
      rw [e] at f
      exact ⟨[], s.runs, rfl, rfl, by rw [Mem.word_eq]; exact congrArg UInt64.toNat f⟩
    | some x =>
      obtain ⟨i, r⟩ := x
      obtain ⟨pre, post, el, rfl, -, -⟩ := last_some e
      rw [e] at f
      exact ⟨pre ++ [r], post, by simp [el], by simp, by rw [Mem.word_eq]; simpa using f.1⟩
  have hc : (word m' 2).toNat = pre.length + post.length := by
    rw [Mem.word_eq]; exact hh'.count.trans (by rw [el, List.length_append])
  have len : s.runs.length = pre.length + post.length := by rw [el, List.length_append]
  have hl := hh'.lays
  -- Its neighbours.
  have hp1 : ∀ k, pre.length = k + 1 → (word m' 5 - 1).toNat = k := fun k h => pred_toNat (by omega)
  have low : (first < if h : word m' 5 - 1 < slots w then
        part m' (word m' 5 - 1) 0 h + part m' (word m' 5 - 1) 1 h else 0) ↔
      (pre.length ≠ 0 ∧ (s.runs[pre.length - 1]?.any fun r => decide (page < r.stop)) = true) := by
    cases hk : pre.length with
    | zero =>
      have z : word m' 5 = 0 := UInt64.toNat_inj.mp (by rw [hi, hk]; rfl)
      rw [dite_eq_right (by rw [slot_lt m', z]; simp only [UInt64.toNat_sub, UInt64.toNat_zero, UInt64.toNat_one]; omega)]
      simp [UInt64.lt_iff_toNat_lt]
    | succ k =>
      have b : k < s.runs.length := by omega
      have := hp1 k hk
      have c : word m' 5 - 1 < slots w := by rw [slot_lt m']; omega
      have a : At m' (word m' 5 - 1).toNat s.runs[k] := by
        have := hl k b; rw [Nat.zero_add] at this; rwa [hp1 k hk]
      have x0 := part_eq (k := 0) c (by decide) a
      have x1 := part_eq (k := 1) c (by decide) a
      have sl := (g.sound s.runs[k] (List.getElem_mem b)).low
      simp only [Run.stop, small, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, field] at x0 x1 sl
      rw [dite_eq_left c, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, x0, x1, e1,
        Nat.mod_eq_of_lt (by omega)]
      simp [List.getElem?_eq_getElem b, Run.stop]
      exact decide_eq_true_iff.symm
  have high : ((if h : word m' 5 < slots w then
        if word m' 5 < word m' 2 then part m' (word m' 5) 0 h else stop else stop) < stop) ↔
      (s.runs[pre.length]?.any fun r => decide (r.first < page + count)) = true := by
    by_cases b : pre.length < s.runs.length
    · have c : word m' 5 < slots w := by rw [slot_lt m']; omega
      have a : At m' (word m' 5).toNat s.runs[pre.length] := by
        have := hl _ b; rw [Nat.zero_add] at this; rwa [hi]
      have x0 := part_eq (k := 0) c (by decide) a
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, field] at x0
      rw [dite_eq_left c, ite_eq_left (UInt64.lt_iff_toNat_lt.mpr (by omega)), UInt64.lt_iff_toNat_lt, x0, e2']
      simp only [List.getElem?_eq_getElem b, Option.any_some, decide_eq_true_eq]
    · rw [List.getElem?_eq_none (by omega)]
      have n : ¬ word m' 5 < word m' 2 := fun x => by
        have := UInt64.lt_iff_toNat_lt.mp x; omega
      simp only [ite_eq_right n, dite_eq_ite, ite_self, Option.any_none]
      simp [UInt64.lt_irrefl]
  have big : 4503599627370496 < stop ↔ pageLimit < page + count := by
    rw [UInt64.lt_iff_toNat_lt, e2', small]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [hs, show Run.stop ⟨page, count, .free, .free, 0⟩ = page + count from rfl]
  have all := or_congr big (or_congr low high)
  by_cases c : pageLimit < page + count ∨
      (pre.length ≠ 0 ∧ (s.runs[pre.length - 1]?.any fun r => decide (page < r.stop)) = true) ∨
      (s.runs[pre.length]?.any fun r => decide (r.first < page + count)) = true
  · rw [ite_eq_left (all.mpr c), ite_eq_left c]
    exact refuse hh' .invalidParameter 1 rfl (by omega)
  rw [ite_eq_right fun x => c (all.mp x), ite_eq_right c]
  have hkey := hh'.key
  have fine : (word m' 5 < slots w ∧ word m' 2 < slots w ∧ word m' 3 ≠ 18446744073709551615) ↔
      s.key + 1 < 2 ^ 64 ∧ s.runs.length + 1 ≤ room w := by
    rw [slot_lt m', slot_lt m', hi, hc, ne_eq, ← UInt64.toNat_inj, Mem.word_eq, len]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hkey]
    have := g.key
    omega
  by_cases ok : s.key + 1 < 2 ^ 64 ∧ s.runs.length + 1 ≤ room w
  case neg =>
    rw [ite_eq_right ok, dite_eq_right fun x => ok (fine.mp x)]
    exact refuse hh' .outOfResources 2 rfl (by omega)
  have ok' := fine.mpr ok
  rw [ite_eq_left ok, dite_eq_left ok']
  have t1 : s.runs.take pre.length = pre := by rw [el]; simp
  have t2 : s.runs.drop pre.length = post := by rw [el]; simp
  rw [t1, t2]
  rw [el] at hl
  obtain ⟨g1, g2, g3, g4⟩ := gap_did (up := 1) (by rw [List.length_append]; exact hh'.count.trans len)
    hl hi (by decide) (by simp only [UInt64.toNat_one, List.length_append]; omega)
  simp only [UInt64.toNat_one] at g3
  have sub : (stop - first).toNat = count := by
    have := stop.toNat_lt
    rw [UInt64.toNat_sub]; omega
  have hs' := g.sound
  rw [el] at hs'
  have limit : page + count ≤ pageLimit := by omega
  have lay : Lays (write (gap (word m' 5) 1 m') (word m' 5) first (stop - first) 7 0 ok'.1) 0
      (pre ++ ⟨page, count, .free, .free, 0⟩ :: post) := by
    rw [Lays.append, Lays.cons]
    refine ⟨g2.write (.inr (by omega)), ?_, ?_⟩
    · rw [Nat.zero_add, ← hi]; exact write_at e1 sub rfl rfl
    · rw [Nat.zero_add]; exact g3.write (.inl (by omega))
  have fd := finish_did (s := s) (address := 0) (n := word m' 2 + 1) lay
    (by rw [UInt64.toNat_add, hc]; simp only [UInt64.toNat_one, List.length_append, List.length_cons]
        omega) hi (by simp) (by simp only [List.length_append, List.length_cons]; omega)
    (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact hs' r (by simp [hr])
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact free_sound (Nat.pos_of_ne_zero c0) limit
        · exact hs' r (by simp [hr]))
    (neat_prefix (b := post) (el ▸ g.neat))
    (by rw [write_low (by decide), g1 3 (by decide)]; exact hkey) ok.1
    (by rw [write_low (by decide), g1 4 (by decide)]; exact hh'.ended)
  obtain ⟨f1, f2, f3, f4⟩ := fd
  refine ⟨f1, ⟨f2, f3⟩, ?_⟩
  simp only [write_rounds, List.length_append, List.length_cons] at f4
  omega

theorem add_shows (g : Good (room w) s) (hh : Holds m s) (start length : UInt64) :
    Answers m (add m start length) (3 * room w)
      (Spec.MemoryMap.add (room w) s ⟨start.toNat, length.toNat⟩) := by
  obtain ⟨h1, h0, -⟩ := clear hh
  refine Answers.cleared ?_
  have lt := room_lt w
  have small : pageLimit = 4503599627370496 := rfl
  have b1 := start.toNat_lt
  have b2 := length.toNat_lt
  have e1 : (start / 4096 + (start % 4096 + 4095) / 4096).toNat =
      (inside ⟨start.toNat, length.toNat⟩).start := by
    simp only [inside, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod]
    omega
  have e2 : (start / 4096 + length / 4096 + (start % 4096 + length % 4096) / 4096).toNat =
      (start.toNat + length.toNat) / 4096 := by
    simp only [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod]
    omega
  have e3 : (inside ⟨start.toNat, length.toNat⟩).length =
      (start.toNat + length.toNat) / 4096 - (inside ⟨start.toNat, length.toNat⟩).start := rfl
  exact addPages_shows g h1 h0 e1 (by rw [e1, e2, e3])

/-! ## Taking what the firmware needs -/

/-- The most rounds that taking a range may need. -/
def takeRounds (w : UInt64) : Nat := (room w + 1) * (3 * room w + 1)

theorem takeDown_shows {kind_ first : UInt64} {kind : Kind} (ha : Spec.MemoryMap.askable kind = true)
    (hr : kind.isRuntime = false) (hk : kind_.toNat = number kind) {first' : Nat}
    (hf : first.toNat = first') (most : Nat) :
    ∀ {most_ stop : UInt64} {m : Mem w} {s : State}, most_.toNat = most → Good (room w) s →
    Holds m s → m.read 0 = 2 → m.read 1 = 0 →
    Answers m (loop most_ stop m fun stop m =>
        let m := last m fun f count tag _ =>
          owner tag == 0 && first < stop && f < stop && first < f + count
        let x := word m 5
        if h : x - 1 < slots w then
          let f := part m (x - 1) 0 h
          let s := f + part m (x - 1) 1 h
          let from_ := if f ≤ first then first else f
          let to := if s ≤ stop then s else stop
          let m := change m (x - 1) from_ (to - from_) (4294967296 + kind_) 0 0
          if word m 0 = 0 then .again from_ (put m 0 2) else .stop m
        else .stop (put m 0 0)) (most * (3 * room w + 1))
      (takeDown (room w) kind first' most stop.toNat s) := by
  have small : pageLimit = 4503599627370496 := rfl
  induction most with
  | zero =>
    intro most_ stop m s h0 g hh r0 r1
    rw [loop, dite_eq_left (UInt64.toNat_inj.mp h0)]
    exact ⟨hh, r0, by omega⟩
  | succ most ih =>
    intro most_ stop m s h0 g hh r0 r1
    have fits := g.fits
    rw [loop, dite_eq_right fun x => by rw [x] at h0; cases h0]
    have tests : Tests s.runs
        (fun f count tag _ => owner tag == 0 && first < stop && f < stop && first < f + count)
        (fun r => r.owner = .free ∧ first' < stop.toNat ∧ r.first < stop.toNat ∧ first' < r.stop) := by
      intro r hr f count tag _ h0 h1 h2 _
      have sr := g.sound r hr
      have low := sr.low
      simp only [Run.stop, small] at low
      dsimp only
      rw [owner_test sr.named h2 .free 0 rfl]
      rw [Bool.and_assoc, Bool.and_assoc, Bool.decide_and, Bool.decide_and, Bool.decide_and]
      simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, h0, h1, hf]
      rw [Nat.mod_eq_of_lt (by omega)]
      rfl
    have hh0 : Holds m.tick s := ⟨hh.count, hh.key, hh.ended, hh.lays⟩
    have l := last_did hh0 fits tests
    have hh' := l.holds hh0
    have rd := l.rounds
    have k1 := l.keeps 1 (by decide)
    rw [Mem.rounds_tick] at rd
    rw [Mem.read_tick, r1] at k1
    unfold takeDown
    dsimp only
    have bound : (most + 1) * (3 * room w + 1) = most * (3 * room w + 1) + 3 * room w + 1 := by
      rw [Nat.succ_mul]; omega
    generalize last m.tick _ = m' at *
    rcases found_at g hh' l with ⟨e, c⟩ | ⟨pre, post, r, e, el, t, sr, hi, c, x0, x1, x2, x3⟩
    · rw [dite_eq_right c, e]
      exact nothing hh' k1 (by rw [bound]; omega)
    rw [dite_eq_left c, e]
    dsimp only
    simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at t
    obtain ⟨t1, t2, t3, t4⟩ := t
    have low := sr.low
    have full := sr.full
    simp only [Run.stop, small] at low t4
    have es : (part m' (word m' 5 - 1) 0 c + part m' (word m' 5 - 1) 1 c).toNat = r.stop := by
      simp only [Run.stop, UInt64.toNat_add, x0, x1]; omega
    generalize part m' (word m' 5 - 1) 0 c + part m' (word m' 5 - 1) 1 c = top at *
    generalize part m' (word m' 5 - 1) 0 c = f at *
    have e1 : (if f ≤ first then first else f).toNat = max r.first first' := by
      split
      next x => rw [UInt64.le_iff_toNat_le] at x; omega
      next x => rw [UInt64.le_iff_toNat_le] at x; omega
    have e2 : (if top ≤ stop then top else stop).toNat = min r.stop stop.toNat := by
      split
      next x => rw [UInt64.le_iff_toNat_le] at x; omega
      next x => rw [UInt64.le_iff_toNat_le] at x; omega
    generalize (if f ≤ first then first else f) = from_ at *
    generalize (if top ≤ stop then top else stop) = to at *
    have e3 : (to - from_).toNat = min r.stop stop.toNat - max r.first first' := by
      have := to.toNat_lt
      rw [UInt64.toNat_sub, e1, e2]; simp only [Run.stop] at *; omega
    have sound : Sound ⟨max r.first first', min r.stop stop.toNat - max r.first first', kind, .own, 0⟩ :=
      ⟨by simp only [Run.stop]; omega, by simp only [Run.stop, small] at *; omega, .inr ha,
        by simp [askable_not_free ha], by simp, by simp, by simp, by simp,
        fun k => by rw [hr] at k; cases k⟩
    have within_ : Within r ⟨max r.first first', min r.stop stop.toNat - max r.first first', kind, .own, 0⟩ :=
      ⟨by simp only; omega, by simp only [Run.stop] at *; omega, .inl (sr.plain (.inl t1))⟩
    have rt : r.kind.isRuntime = true → max r.first first' = r.first ∧
        Run.stop ⟨max r.first first', min r.stop stop.toNat - max r.first first', kind, .own, 0⟩ = r.stop :=
      fun k => by rw [sr.free.mp t1] at k; cases k
    have ch := change_shows (first := from_) (count := to - from_) (tag := 4294967296 + kind_)
      (asked := 0) (address := 0) (reply := .done) g hh' el hi within_ sound rt
      ⟨e1, e3, by
        have := number_lt (.inr ha)
        simp only [field, ownerNumber, UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow,
          Nat.reduceMod, hk]
        omega, rfl⟩ (.inl ⟨rfl, rfl⟩)
    have crd := ch.rounds
    generalize change m' _ _ _ _ _ _ = m'' at *
    rcases change_did (reply := .done) g e sound within_ rt with x | ⟨s', x, cd⟩
    · rw [x] at ch ⊢
      have rp : m''.read 0 = 2 := ch.replies
      rw [ite_eq_right (by rw [Mem.word_eq]; exact fun y => absurd (rp.symm.trans y) (by decide))]
      refine ⟨ch.holds, rp, ?_⟩
      dsimp only
      rw [bound]; omega
    · rw [x] at ch ⊢
      have rp := ch.replies
      rw [ite_eq_left (by rw [Mem.word_eq]; exact rp.1)]
      dsimp only
      rw [← e1]
      have next_ := ih (most_ := most_ - 1) (stop := from_) (m := put m'' 0 2) (pred_toNat h0) cd.good
        (ch.holds.put 0 2 (by decide) (by decide)) (by simp) (by simpa using rp.2)
      exact next_.after (m0 := m) (a := 3 * room w + 1) (by rw [Mem.rounds_put]; omega)
        (by rw [bound]; omega)

theorem take_shows (g : Good (room w) s) (hh : Holds m s) {start length kind_ : UInt64} {kind : Kind}
    (hf : KindFits kind) (hk : kind_.toNat = number kind) :
    Answers m (take m start length kind_) (takeRounds w)
      (Spec.MemoryMap.take (room w) s ⟨start.toNat, length.toNat⟩ kind) := by
  obtain ⟨h1, h0, -⟩ := clear hh
  refine Answers.cleared ?_
  have lt := room_lt w
  have same : (askable kind_ = true ∧ kind_ ≠ 5 ∧ kind_ ≠ 6) ↔
      (Spec.MemoryMap.askable kind = true ∧ (!kind.isRuntime) = true) := by
    rw [askable_eq hf hk, ne_eq, ne_eq, ← UInt64.toNat_inj, ← UInt64.toNat_inj, hk]
    cases kind with
    | custom n =>
      have : 0x70000000 ≤ n := hf.1
      simp only [number, Kind.isRuntime, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
        Bool.not_false]
      refine and_congr_right fun _ => ⟨fun _ => trivial, fun _ => ⟨by omega, by omega⟩⟩
    | _ => simp [number, Kind.isRuntime]
  unfold take Spec.MemoryMap.take
  dsimp only
  generalize put m 1 0 = m at *
  by_cases c : Spec.MemoryMap.askable kind = true ∧ (!kind.isRuntime) = true
  case neg =>
    rw [ite_eq_right c, ite_eq_right fun x => c (same.mp x)]
    exact refuse h1 .invalidParameter 1 rfl (by omega)
  rw [ite_eq_left c, ite_eq_left (same.mpr c)]
  by_cases l0 : length.toNat = 0
  · rw [ite_eq_left l0, ite_eq_left (UInt64.toNat_inj.mp l0)]
    exact nothing h1 h0 (by omega)
  rw [ite_eq_right l0, ite_eq_right fun x => l0 (by rw [x]; rfl)]
  have b1 := start.toNat_lt
  have b2 := length.toNat_lt
  have e1 : (start / 4096).toNat = start.toNat / 4096 := by simp [UInt64.toNat_div]
  have e2 : (start / 4096 + length / 4096 + (start % 4096 + length % 4096 + 4095) / 4096).toNat =
      (around ⟨start.toNat, length.toNat⟩).start + (around ⟨start.toNat, length.toNat⟩).length := by
    simp only [around, ite_eq_right l0, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_mod,
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have e3 : (around ⟨start.toNat, length.toNat⟩).start = start.toNat / 4096 := by
    simp only [around, ite_eq_right l0]
  rw [← e2, e3]
  have t := takeDown_shows (m := put m 0 2) (kind_ := kind_) (first := start / 4096)
    (most_ := slots w + 1)
    (stop := start / 4096 + length / 4096 + (start % 4096 + length % 4096 + 4095) / 4096)
    c.1 (by simpa using c.2) hk e1 (room w + 1)
    (by rw [UInt64.toNat_add, slots_eq m, UInt64.toNat_one]; omega) g
    (h1.put 0 2 (by decide) (by decide)) (by simp) (by simpa using h0)
  exact ⟨t.holds, t.replies, t.rounds⟩

/-! ## Reading an entry -/

/-- UEFI's numbers for an entry, as words 8 to 11 hold them. -/
structure Shown (m : Mem w) (e : Entry) : Prop where
  /-- There is one. -/
  status : m.read 0 = 0
  /-- Its kind. -/
  kind : (m.read 8).toNat = number e.kind
  /-- Its address. -/
  start : (m.read 9).toNat = 4096 * e.pages.start
  /-- Its pages. -/
  length : (m.read 10).toNat = e.pages.length
  /-- Its attributes. -/
  attributes : (m.read 11).toNat = e.attributes

theorem attributes_eq {k : UInt64} {kind : Kind} (h : Named kind) (e : k.toNat = number kind) :
    (if k = 5 ∨ k = 6 then (0x8000000000000008 : UInt64) else 8).toNat =
      Spec.MemoryMap.attributes kind := by
  have same : (k = 5 ∨ k = 6) ↔ kind.isRuntime = true := by
    rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, e]
    cases kind with
    | custom n =>
      have : 0x70000000 ≤ n := by
        rcases h with h | h
        · cases h
        · simp only [Spec.MemoryMap.askable, Bool.decide_and, Bool.and_eq_true,
            decide_eq_true_eq] at h
          exact h.1
      simp only [number, Kind.isRuntime, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      constructor
      · intro x; omega
      · intro x; cases x
    | _ => simp [number, Kind.isRuntime]
  unfold Spec.MemoryMap.attributes
  by_cases c : kind.isRuntime = true
  · rw [ite_eq_left c, ite_eq_left (same.mpr c)]; rfl
  · rw [ite_eq_right c, ite_eq_right fun x => c (same.mp x)]; rfl

/-- `entry` shows what `GetMemoryMap` should, and leaves the state alone. -/
theorem entry_shows (g : Good (room w) s) (hh : Holds m s) (i : UInt64) :
    Holds (entry m i) s ∧ (entry m i).rounds = m.rounds ∧
      match s.map[i.toNat]? with
      | none => (entry m i).read 0 = 3
      | some e => Shown (entry m i) e := by
  have fits := g.fits
  have hc := hh.count
  have none_ : Holds (put m 0 3) s ∧ (put m 0 3).rounds = m.rounds ∧ (put m 0 3).read 0 = 3 :=
    ⟨hh.put 0 3 (by decide) (by decide), rfl, by simp⟩
  unfold entry State.map
  rw [List.getElem?_map]
  by_cases b : i.toNat < s.runs.length
  case neg =>
    rw [List.getElem?_eq_none (by omega)]
    have n : ¬ i < word m 2 := by rw [UInt64.lt_iff_toNat_lt, Mem.word_eq]; exact hc.symm ▸ b
    by_cases c : i < slots w
    · rw [dite_eq_left c, ite_eq_right n]; exact none_
    · rw [dite_eq_right c]; exact none_
  have c : i < slots w := by rw [slot_lt m]; omega
  have a : At m i.toNat s.runs[i.toNat] := by
    have := hh.lays _ b; rwa [Nat.zero_add] at this
  have sr := g.sound _ (List.getElem_mem b)
  rw [List.getElem?_eq_getElem b, dite_eq_left c,
    ite_eq_left (by rw [UInt64.lt_iff_toNat_lt, Mem.word_eq]; exact hc.symm ▸ b)]
  generalize s.runs[i.toNat] = r at *
  have x0 := part_eq (k := 0) c (by decide) a
  have x1 := part_eq (k := 1) c (by decide) a
  have x2 := part_eq (k := 2) c (by decide) a
  have low := sr.low
  have nl := number_lt sr.named
  simp only [Run.stop, pageLimit, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, field] at x0 x1 x2 low
  have xk : (part m i 2 c % 4294967296).toNat = number r.kind := by
    simp only [UInt64.toNat_mod, x2, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  dsimp only [Option.map_some]
  refine ⟨?_, rfl, ?_⟩
  · exact ((((hh.put _ _ _ (by decide)).put _ _ _ (by decide)).put _ _ _ (by decide)).put _ _ _
      (by decide)).put _ _ _ (by decide)
  · refine ⟨by simp, by simpa [Run.entry] using xk, ?_, by simpa [Run.entry] using x1,
      by simpa [Run.entry] using attributes_eq sr.named xk⟩
    simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Run.entry]
    simp [UInt64.toNat_mul, x0]; have := sr.full; omega

end LeanBoot.Core.MemoryMap
