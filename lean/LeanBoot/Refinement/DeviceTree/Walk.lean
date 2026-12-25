-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.DeviceTree.Open

/-!
# Device tree reader: the walk over the tree

The loop over the structure block answers what the specification's walk answers, in a
number of rounds that is at most four for each byte.
-/

-- A chain of stores is simplified by one list of rules, not all of use in each place.
set_option linter.unusedSimpArgs false

namespace LeanBoot.Core.DeviceTree

open LeanBoot.Spec.DeviceTree
open Mem (word put)

variable {n w : UInt64} {t : Input n} {h : Header} {m : Mem w} {node : Node}

/-- Where the walk stands before each piece of the structure block. `first` is where the
block starts, `base` the rounds made before it, and `p` the place reached. -/
structure Stands (t : Input n) (h : Header) (first base p : Nat) (m : Mem w) (o : List Node)
    (reading : Bool) (found : List Finding) : Prop where
  /-- Work is under way. -/
  status : m.read 0 = 1
  /-- The findings so far. -/
  holds : Holds m found
  /-- How many nodes are open. -/
  depth : (m.read 2).toNat = o.length
  /-- Fewer than there are bytes. -/
  shallow : o.length ≤ p
  /-- Whether the innermost one's properties are not over. -/
  phase : m.read 3 = if reading then 1 else 0
  /-- What is kept of the others. -/
  settled : Settled t h m (if reading then o.tail else o)
  /-- What is known of the innermost one, and the rounds made. A node whose properties are
  not over is read once more, so its bytes have paid for one round only. -/
  top : if reading then ∃ a rest, o = a :: rest ∧ first + 4 ≤ a.name.start ∧ a.name.start ≤ p ∧
      (o.length ≤ 3 → Known t h m a (p - a.name.start)) ∧
      m.rounds + 4 * first + 12 ≤ base + 3 * a.name.start + p
    else m.rounds + 4 * first ≤ base + 4 * p
  /-- The place is in the block. -/
  after : first ≤ p

theorem align_eq (x : UInt64) (hx : x.toNat < 2 ^ 63) :
    (DeviceTree.align x).toNat = Spec.DeviceTree.align x.toNat := by
  simp only [DeviceTree.align, Spec.DeviceTree.align, UInt64.toNat_add, UInt64.toNat_mul,
    UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem align_le (x : Nat) : x ≤ Spec.DeviceTree.align x ∧ Spec.DeviceTree.align x ≤ x + 3 := by
  unfold Spec.DeviceTree.align; omega

/-- What the walk leaves. -/
def Walked (base : Nat) (ans : Answer) (m' : Mem w) : Prop :=
  Shows m' ans ∧ m'.rounds ≤ base + 4 * 2097152 + 16

/-- The step common to a node that opens and one that closes: the properties of the
innermost one end. -/
theorem Stands.settle {first base p : Nat} {o : List Node} {reading : Bool}
    {found : List Finding} (s : Stands t h first base p m o reading found) :
    ∃ r, Did [0, 1, 6, 7, 8, 9, 10, 11, 12, 13] m (DeviceTree.settle t m)
        (if reading then Spec.DeviceTree.describe t.view h (roomIn w) o found else .ok found) r ∧
      Settled t h (DeviceTree.settle t m) o ∧
      (DeviceTree.settle t m).rounds + 4 * first ≤ base + 4 * p + 1 := by
  cases reading with
  | false =>
    have ht : m.rounds + 4 * first ≤ base + 4 * p := s.top
    have d := settle_did (most := 0) s.holds s.status s.depth s.phase s.settled
      (fun e => by cases e)
    exact ⟨_, d.1, d.2, by have := d.1.rounds; omega⟩
  | true =>
    obtain ⟨a, rest, rfl, h1, h2, hk, hr⟩ := s.top
    have d := settle_did (most := p - a.name.start) s.holds s.status s.depth s.phase s.settled
      (fun _ b r e hl => by cases e; exact hk hl)
    exact ⟨_, d.1, d.2, by have := d.1.rounds; omega⟩

theorem Stands.tick {first base p : Nat} {o : List Node} {reading : Bool} {found : List Finding}
    (s : Stands t h first base p m o reading found) :
    Stands t h first (base + 1) p m.tick o reading found := by
  refine ⟨s.status, s.holds.tick, s.depth, s.shallow, s.phase,
    s.settled.keeps (m := m) (m' := m.tick) (l := []) (fun _ _ _ => rfl) (by simp), ?_, s.after⟩
  have ht := s.top
  cases reading with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Mem.rounds_tick] at ht ⊢; omega
  | true =>
    obtain ⟨a, rest, e, h1, h2, hk, hr⟩ := ht
    refine ⟨a, rest, e, h1, h2, fun hl => (hk hl).keeps (Keeps.refl [] m) (by simp), ?_⟩
    simp only [Mem.rounds_tick]; omega

theorem Stands.quiet {l : List Nat} {m' : Mem w} {r first base p : Nat} {o : List Node}
    {reading : Bool} {found : List Finding} (s : Stands t h first base p m o reading found)
    (q : Quiet l m m' r) (hl : ∀ j ∈ l, 9 ≤ j ∧ j < 16) :
    Stands t h first (base + r) p m' o reading found := by
  have no : ∀ j, j < 9 → j ∉ l := fun j hj x => by have := hl j x; omega
  have hr := q.rounds
  refine ⟨by rw [q.keeps 0 (by omega) (no 0 (by omega))]; exact s.status, q.holds _ s.holds,
    by rw [q.keeps 2 (by omega) (no 2 (by omega))]; exact s.depth, s.shallow,
    by rw [q.keeps 3 (by omega) (no 3 (by omega))]; exact s.phase,
    s.settled.keeps q.keeps ⟨no 6 (by omega), no 7 (by omega), no 8 (by omega)⟩, ?_, s.after⟩
  have ht := s.top
  cases reading with
  | false => simp only [Bool.false_eq_true, ite_false] at ht ⊢; omega
  | true =>
    obtain ⟨a, rest, e, h1, h2, hk, hr⟩ := ht
    exact ⟨a, rest, e, h1, h2, fun hl' => (hk hl').keeps q.keeps fun j hj => Or.inl (hl j hj),
      by omega⟩

/-- Going on to a later place, which pays for the rounds made. -/
theorem Stands.advance {first base base' p p' : Nat} {o : List Node} {reading : Bool}
    {found : List Finding} (s : Stands t h first base' p m o reading found) (hp : p ≤ p')
    (hb : base' + p ≤ base + p') : Stands t h first base p' m o reading found := by
  refine ⟨s.status, s.holds, s.depth, Nat.le_trans s.shallow hp, s.phase, s.settled, ?_,
    Nat.le_trans s.after hp⟩
  have ht := s.top
  cases reading with
  | false => simp only [Bool.false_eq_true, ite_false] at ht ⊢; omega
  | true =>
    obtain ⟨a, rest, e, h1, h2, hk, hr⟩ := ht
    refine ⟨a, rest, e, h1, by omega, fun hl => ?_, by omega⟩
    have k := hk hl
    exact ⟨k.slots, k.start, k.length, k.small, fun _ _ e => by have := k.short _ _ e; omega⟩

/-- Refusing the tree, while the status says malformed. -/
theorem Stands.refuse {first base base' p : Nat} {o : List Node} {reading : Bool}
    {found : List Finding} (s : Stands t h first base' p m o reading found)
    (hp : p ≤ 2097152 + 3) (hb : base' ≤ base + 1) : Walked base (.error .malformed) m := by
  refine ⟨s.status, ?_⟩
  have ht := s.top
  cases reading with
  | false => simp only [Bool.false_eq_true, ite_false] at ht; omega
  | true => obtain ⟨a, rest, e, h1, h2, hk, hr⟩ := ht; omega

theorem walk_did (hf : Fits n h) {strings size stop p : UInt64} {found : List Finding}
    (hs : strings.toNat = h.strings.start) (hz : size.toNat = h.strings.length)
    (he : stop.toNat = h.structure_.start + h.structure_.length)
    (hp : p.toNat = h.structure_.start)
    (s : Stands t h h.structure_.start m.rounds p.toNat m [] false found) :
    Walked m.rounds (Spec.DeviceTree.walk t.view h (roomIn w) n.toNat p.toNat [] false found)
      (DeviceTree.walk t strings size stop p m) := by
  have hin := hf.inside
  have hsm := hf.small
  have htot := hf.total
  have hst := hf.start
  unfold DeviceTree.walk
  generalize hans : Spec.DeviceTree.walk _ _ _ _ _ _ _ _ = ans
  refine loop_rule
    (P := fun left p' m' => p'.toNat ≤ stop.toNat + 3 ∧ ∃ o reading found',
      Stands t h h.structure_.start m.rounds p'.toNat m' o reading found' ∧
      Spec.DeviceTree.walk t.view h (roomIn w) left p'.toNat o reading found' = ans)
    (Q := Walked m.rounds ans) ?_ ?_ ?_
  case refine_3 => exact ⟨by omega, [], false, found, s, hans⟩
  case refine_2 =>
    rintro x m' ⟨h1, o, reading, found', s, e⟩
    subst e
    exact s.refuse (by omega) (by omega)
  clear s hans
  rintro left p' m' ⟨hle, o, reading, found', s0, e⟩
  have s := s0.tick
  generalize m'.tick = m1 at s
  clear s0 m'
  have e4 : (p' + 4).toNat = p'.toNat + 4 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have refused : ∀ {a}, a = ans → a = .error .malformed → Walked m.rounds ans m1 := by
    rintro a rfl rfl; exact s.refuse (by omega) (by omega)
  have lt : (stop < p' + 4) ↔ stop.toNat < p'.toNat + 4 := by rw [UInt64.lt_iff_toNat_lt, e4]
  rw [Spec.DeviceTree.walk, ← he] at e
  simp only [lt]
  by_cases c : stop.toNat < p'.toNat + 4
  · simp only [ite_eq_left c]
    exact refused e (by simp [token?, c])
  simp only [ite_eq_right c]
  have hT := cell_eq t p' (by omega)
  have is_ : ∀ k : UInt64, (t.cell p' = k) = (t.view.big p'.toNat 4 = k.toNat) := by
    intro k; rw [← UInt64.toNat_inj, hT]
  simp only [is_, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  by_cases t3 : t.view.big p'.toNat 4 = 3
  case pos =>
    simp only [t3, ite_true, Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have e8 : (p' + 8).toNat = p'.toNat + 8 := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    have e12 : (p' + 12).toNat = p'.toNat + 12 := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    have l12 : (stop < p' + 12) ↔ stop.toNat < p'.toNat + 12 := by
      rw [UInt64.lt_iff_toNat_lt, e12]
    simp only [l12]
    by_cases c12 : stop.toNat < p'.toNat + 12
    · simp only [c12, or_true, ite_true]
      exact refused e (by simp [token?, c, t3, c12])
    have h4 := cell_eq t (p' + 4) (by omega)
    have h8 := cell_eq t (p' + 8) (by omega)
    rw [e4] at h4; rw [e8] at h8
    have b4 := big4_lt t.view (p'.toNat + 4)
    have b8 := big4_lt t.view (p'.toNat + 8)
    have elen : (p' + 12 + t.cell (p' + 4)).toNat = p'.toNat + 12 + t.view.big (p'.toNat + 4) 4 := by
      rw [UInt64.toNat_add, e12, h4]; omega
    have llen : (stop < p' + 12 + t.cell (p' + 4)) ↔
        stop.toNat < p'.toNat + 12 + t.view.big (p'.toNat + 4) 4 := by
      rw [UInt64.lt_iff_toNat_lt, elen]
    simp only [llen]
    have hph := s.phase
    by_cases cl : stop.toNat < p'.toNat + 12 + t.view.big (p'.toNat + 4) 4
    · simp only [cl, ite_true]
      rw [ite_self]
      exact refused e (by simp [token?, c, t3, c12, cl])
    have tok : token? t.view stop.toNat p'.toNat = some (.property (t.view.big (p'.toNat + 8) 4)
        ⟨p'.toNat + 12, t.view.big (p'.toNat + 4) 4⟩,
        Spec.DeviceTree.align (p'.toNat + 12 + t.view.big (p'.toNat + 4) 4)) := by
      simp [token?, c, t3, c12, cl]
    rw [tok] at e
    have al := align_le (p'.toNat + 12 + t.view.big (p'.toNat + 4) 4)
    cases reading with
    | false =>
      simp only [hph, Bool.false_eq_true, ite_false, true_or, ite_true]
      exact refused e rfl
    | true =>
      obtain ⟨a, rest, rfl, g1, g2, hk, hr⟩ := s.top
      simp only at e
      simp only [hph, ite_true, c12, cl, or_false, ite_false, show ((1 : UInt64) = 0) = False by decide]
      have eal := align_eq (p' + 12 + t.cell (p' + 4)) (by omega)
      rw [elen] at eal
      refine ⟨by omega, _, true, found', ?_, by rw [eal]; exact e⟩
      rw [eal]
      generalize Spec.DeviceTree.align _ = p2 at *
      have q := note_quiet (t := t) (m := m1) strings size (t.cell (p' + 8)) (p' + 12)
        (t.cell (p' + 4))
      have hdep := s.depth
      have hsh := s.shallow
      simp only [List.length_cons] at hdep hsh
      refine ⟨by rw [q.keeps 0 (by omega) (by simp)]; exact s.status, q.holds _ s.holds,
        by rw [q.keeps 2 (by omega) (by simp)]; exact hdep, by simp only [List.length_cons]; omega,
        by rw [q.keeps 3 (by omega) (by simp)]; exact hph,
        Settled.keeps (o := rest) q.keeps (by simp) s.settled, ?_, by have := s.after; omega⟩
      refine ⟨_, rest, rfl, g1, by simp only; omega, fun hl => ?_, ?_⟩
      · rw [← h8]
        exact note_known hf (hk hl) (by rw [hdep]; exact hl) hs hz (by omega) e12 h4 (by simp)
          (by simp only; omega) (by simp only; omega) (by simp only; omega)
      · have := q.rounds; simp only; omega
  by_cases t1 : t.view.big p'.toNat 4 = 1
  case pos =>
    simp only [t1, ite_true, Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      show (1 = 3) = False by simp, ite_false]
    have fz := firstZero_eq (t := t) (m := m1) (p' + 4) stop (by omega) (by omega)
    rw [e4] at fz
    have tok : token? t.view stop.toNat p'.toNat =
        (Spec.DeviceTree.firstZero t.view (p'.toNat + 4) stop.toNat).map fun z =>
          (.opens ⟨p'.toNat + 4, z - (p'.toNat + 4)⟩, Spec.DeviceTree.align (z + 1)) := by
      simp [token?, c, t1]
    rw [tok] at e
    generalize Spec.DeviceTree.firstZero t.view (p'.toNat + 4) stop.toNat = z at fz e
    generalize firstZero t (p' + 4) stop m1 = m2 at fz
    match z with
    | none =>
      obtain ⟨q, hz13⟩ := fz
      rw [e4] at q
      simp only [hz13, ite_true]
      have s2 := s.quiet q (by simp)
      simp only [Option.map_none] at e
      subst e
      refine ⟨s2.status, ?_⟩
      have ht := s2.top
      have := s2.after
      cases reading with
      | false => simp only [Bool.false_eq_true, ite_false] at ht; omega
      | true => obtain ⟨a, rest, e, h1, h2, hk, hr⟩ := ht; omega
    | some z =>
      obtain ⟨q, hz13, z1, z2, -, -⟩ := fz
      rw [e4] at q z1
      have ne : m2.read 13 ≠ stop := by intro e; rw [e] at hz13; omega
      simp only [ne, ite_false]
      have s2 := s.quiet q (by simp)
      clear s
      simp only [Option.map_some] at e
      obtain ⟨r, d, st, hr⟩ := s2.settle
      have sh := d.shows_
      generalize (if reading = true then Spec.DeviceTree.describe t.view h (roomIn w) o found'
        else Except.ok found') = ans' at sh d e
      generalize hm3 : DeviceTree.settle t m2 = m3 at *
      by_cases z0 : m3.read 0 = 0
      · obtain ⟨found2, rfl, hh2⟩ := sh.zero z0
        simp only [z0, ite_true]
        have ez : (m2.read 13 + 1).toNat = z + 1 := by
          simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hz13]
          omega
        have eal := align_eq (m2.read 13 + 1) (by omega)
        rw [ez] at eal
        have al := align_le (z + 1)
        have el : (m2.read 13 - (p' + 4)).toNat = z - (p'.toNat + 4) := by
          rw [UInt64.toNat_sub, hz13, e4]; omega
        have hd3 : (m3.read 2).toNat = o.length := by
          rw [d.keeps 2 (by omega) (by simp)]; exact s2.depth
        have hsh := s2.shallow
        have pu := push_did (t := t) (h := h) (p' + 4) (m2.read 13 - (p' + 4)) hd3 (by omega)
          (by omega) (Spec.DeviceTree.align (z + 1) - (p'.toNat + 4))
        rw [e4, el] at pu
        have haf := s2.after
        refine ⟨by omega, _, true, found2, ?_, by rw [eal]; exact e⟩
        rw [eal]
        refine ⟨pu.status, pu.quiet.holds _ hh2, pu.deeper, by simp only [List.length_cons]; omega,
          pu.reading, Settled.keeps (o := o) pu.quiet.keeps (by simp) st, ?_, by omega⟩
        refine ⟨_, o, rfl, by simp only; omega, by simp only; omega,
          fun hl => pu.known (by simp only [List.length_cons] at hl; omega), ?_⟩
        have := pu.quiet.rounds
        simp only; omega
      · obtain ⟨e2, rfl⟩ := sh.nonzero z0
        simp only [z0, ite_false]
        subst e
        exact ⟨sh, by omega⟩
  by_cases t2 : t.view.big p'.toNat 4 = 2
  case pos =>
    simp only [t2, ite_true, Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      show (2 = 3) = False by simp, show (2 = 1) = False by simp, ite_false]
    have tok : token? t.view stop.toNat p'.toNat = some (.closes, p'.toNat + 4) := by
      simp [token?, c, t2]
    rw [tok] at e
    match o with
    | [] =>
      have : m1.read 2 = 0 := UInt64.toNat_inj.mp s.depth
      simp only [this, ite_true]
      exact refused e rfl
    | a :: rest =>
      have ne : m1.read 2 ≠ 0 := by
        intro e0; have := s.depth; rw [e0] at this; simp at this
      simp only [ne, ite_false]
      simp only at e
      obtain ⟨r, d, st, hr⟩ := s.settle
      have sh := d.shows_
      generalize (if reading = true then
        Spec.DeviceTree.describe t.view h (roomIn w) (a :: rest) found'
        else Except.ok found') = ans' at sh d e
      generalize DeviceTree.settle t m1 = m3 at *
      by_cases z0 : m3.read 0 = 0
      · obtain ⟨found2, rfl, hh2⟩ := sh.zero z0
        simp only [z0, ite_true]
        have hd3 : (m3.read 2).toNat = rest.length + 1 := by
          rw [d.keeps 2 (by omega) (by simp)]; exact s.depth
        have one : (m3.read 2 = 1) ↔ rest = [] := by
          rw [← UInt64.toNat_inj, hd3, ← List.length_eq_zero_iff]; simp
        simp only [one]
        by_cases r0 : rest = []
        · simp only [r0, ite_true] at e ⊢
          subst e
          exact ⟨sh, by omega⟩
        · simp only [r0, ite_false] at e ⊢
          have hsh := s.shallow
          simp only [List.length_cons] at hsh
          have haf := s.after
          have hd4 : (m3.read 2 - 1).toNat = rest.length := by
            rw [UInt64.toNat_sub, hd3]; simp only [UInt64.toNat_ofNat]; omega
          have q : Quiet [0, 2, 3] m3 (((m3.put 0 1).put 2 (m3.read 2 - 1)).put 3 0) 0 :=
            (((Quiet.refl _ m3).put _ _ _ (by simp) (by simp)).put _ _ _ (by simp) (by simp)).put
              _ _ _ (by simp) (by simp)
          refine ⟨by omega, rest, false, found2, ?_, by rw [e4]; exact e⟩
          rw [e4]
          refine ⟨by simp, q.holds _ hh2, by simpa using hd4, by omega, by simp,
            Settled.keeps (o := rest) q.keeps (by simp) st.tail, ?_, by omega⟩
          have := q.rounds
          simp only [Bool.false_eq_true, ite_false]
          omega
      · obtain ⟨e2, rfl⟩ := sh.nonzero z0
        simp only [z0, ite_false]
        subst e
        exact ⟨sh, by omega⟩
  by_cases t4 : t.view.big p'.toNat 4 = 4
  case pos =>
    simp only [t4, ite_true, show (4 = 3) = False by simp, show (4 = 1) = False by simp,
      show (4 = 2) = False by simp, ite_false]
    have tok : token? t.view stop.toNat p'.toNat = some (.nothing, p'.toNat + 4) := by
      simp [token?, c, t4]
    rw [tok] at e
    exact ⟨by omega, o, reading, found', by rw [e4]; exact s.advance (by omega) (by omega),
      by rw [e4]; exact e⟩
  simp only [t1, t2, t3, t4, ite_false]
  exact refused e (by simp [token?, c, t1, t2, t3, t4])

end LeanBoot.Core.DeviceTree
