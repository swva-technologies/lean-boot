-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Loader.Relocations
import LeanBoot.Rows.Refinement

/-!
# Program loader: reading the sections

The core writes the parts that the specification lists, and keeps with them what it needs of
all of them: where the last one ends, whether one holds the start of the program, and where
the table of relocations is.
-/

namespace LeanBoot.Core.Loader

open LeanBoot.Spec.Loader (Cursor Next Part Access Refusal)
open Mem (word put)
open Rows

variable {n w : UInt64} (t : Input n) {m m' : Mem w}

/-- The access that a number names. -/
def accessOf : Nat → Access
  | 1 => .data
  | 2 => .code
  | _ => .constants

/-- The part in place `i`. -/
noncomputable def partAt (m : Mem w) (i : Nat) : Part :=
  ⟨⟨(m.read (32 + 4 * i)).toNat, (m.read (32 + 4 * i + 1)).toNat⟩,
    (m.read (32 + 4 * i + 2)).toNat, (m.read (32 + 4 * i + 3)).toNat / 4,
    accessOf ((m.read (32 + 4 * i + 3)).toNat % 4)⟩

theorem partAt_same (h : ∀ j, 32 ≤ j → m'.read j = m.read j) (i : Nat) :
    partAt m' i = partAt m i := by
  unfold partAt
  rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

theorem partAt_write {i a b c d : UInt64} {h : i < slots w} (j : Nat) :
    partAt (write m i a b c d h) j = if j = i.toNat then
      ⟨⟨a.toNat, b.toNat⟩, c.toNat, d.toNat / 4, accessOf (d.toNat % 4)⟩ else partAt m j := by
  unfold partAt
  simp only [write_read]
  by_cases e : j = i.toNat
  · subst e; simp
  · simp only [ite_eq_right e]
    repeat rw [ite_eq_right (by omega)]

/-- What is asked of every part: which holds the start of the program, and which gives the
table of relocations. -/
structure Asked where
  /-- Where the program starts. -/
  entry : UInt64
  /-- The address of the table. -/
  address : UInt64
  /-- Its length. -/
  length : UInt64
  /-- They are 32-bit numbers. -/
  small : entry.toNat < 2 ^ 32 ∧ address.toNat < 2 ^ 32 ∧ length.toNat < 2 ^ 32

/-- The words hold these parts. -/
structure Read (m : Mem w) (a : Asked) (ps : List Part) : Prop where
  /-- Each is in its place. -/
  each : ∀ i, (h : i < ps.length) → partAt m i = ps[i]
  /-- Word 10 is the page after the last. -/
  stop : (m.read 10).toNat = Spec.Loader.stop ps
  /-- Word 11 says whether one holds the start. -/
  starts : m.read 11 = if ps.any (·.runs a.entry.toNat) then 1 else 0
  /-- Word 12 is the place of the table. -/
  table : (m.read 12).toNat = match Spec.Loader.place ps a.address.toNat a.length.toNat with
    | some p => p + 1
    | none => 0

/-- Numbers of a part that the format can give. -/
structure Small (p : Part) : Prop where
  /-- The place in the file. -/
  start : p.source.start < 2 ^ 32
  /-- The length there. -/
  length : p.source.length < 2 ^ 32
  /-- The first page. -/
  first : p.first ≤ 2 ^ 21
  /-- How many. -/
  pages : p.pages ≤ 2 ^ 21

/-- Words that no reading of a part changes. -/
def Kept (m m' : Mem w) : Prop := ∀ j < 32, j ≠ 0 → j ≠ 10 → j ≠ 11 → j ≠ 12 → m'.read j = m.read j

theorem Kept.trans {m'' : Mem w} (h : Kept m m') (h' : Kept m' m'') : Kept m m'' :=
  fun j a b c d e => (h' j a b c d e).trans (h j a b c d e)

theorem up_eq {x : UInt64} (h : x.toNat < 2 ^ 32) : (up x).toNat = Spec.Loader.up x.toNat := by
  simp only [up, Spec.Loader.up, UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
  omega

theorem add_did (a : Asked) {ps : List Part} (r : Read m a ps) {i place held first pages access : UInt64}
    {h : i < slots w} (hi : i.toNat = ps.length) {p : Part} (s : Small p)
    (e0 : place.toNat = p.source.start) (e1 : held.toNat = p.source.length)
    (e2 : first.toNat = p.first) (e3 : pages.toNat = p.pages) (e4 : access.toNat < 4)
    (e5 : accessOf access.toNat = p.access) :
    Read (add m i place held first pages access a.entry a.address a.length h) a (ps ++ [p]) ∧
      Kept m (add m i place held first pages access a.entry a.address a.length h) ∧
      (add m i place held first pages access a.entry a.address a.length h).read 0 = m.read 0 ∧
      (add m i place held first pages access a.entry a.address a.length h).rounds = m.rounds := by
  obtain ⟨s0, s1, s2, s3⟩ := s
  obtain ⟨a0, a1, a2⟩ := a.small
  have stop_ : (first + pages).toNat = p.stop := by
    rw [UInt64.toNat_add, e2, e3, Spec.Loader.Part.stop]; omega
  have tag : (4 * pages + access).toNat = 4 * p.pages + access.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have start_ : (4096 * first).toNat = 4096 * p.first := by
    simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have code : access = 2 ↔ p.access = .code := by
    rw [← e5, ← UInt64.toNat_inj, show (2 : UInt64).toNat = 2 from rfl]
    have : access.toNat = 0 ∨ access.toNat = 1 ∨ access.toNat = 2 ∨ access.toNat = 3 := by omega
    rcases this with x | x | x | x <;> rw [x] <;> decide
  have runs : (access = 2 ∧ first ≤ a.entry / 4096 ∧ a.entry / 4096 < first + pages) ↔
      p.runs a.entry.toNat = true := by
    simp only [Spec.Loader.Part.runs, decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true, code,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, stop_, e2, UInt64.toNat_div,
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have gives : (4096 * first ≤ a.address ∧ a.address + a.length ≤ 4096 * first + held) ↔
      p.gives a.address.toNat a.length.toNat = true := by
    simp only [Spec.Loader.Part.gives, decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true,
      UInt64.le_iff_toNat_le, UInt64.toNat_add, start_, e1]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have found : 4096 * first ≤ a.address → (place + (a.address - 4096 * first) + 1).toNat =
      p.source.start + (a.address.toNat - 4096 * p.first) + 1 := by
    intro le
    rw [UInt64.le_iff_toNat_le, start_] at le
    have : (a.address - 4096 * first).toNat = a.address.toNat - 4096 * p.first := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, start_]; exact le), start_]
    simp only [UInt64.toNat_add, this, e0, UInt64.toNat_one]
    omega
  have three : Spec.Loader.place (ps ++ [p]) a.address.toNat a.length.toNat =
      if p.gives a.address.toNat a.length.toNat then
        some (p.source.start + (a.address.toNat - 4096 * p.first))
      else Spec.Loader.place ps a.address.toNat a.length.toNat := by
    simp only [Spec.Loader.place, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have low : ∀ j < 32, (write m i place held first (4 * pages + access) h).read j = m.read j :=
    fun j hj => write_low hj
  have high : ∀ j, 32 ≤ j → (add m i place held first pages access a.entry a.address a.length
      h).read j = (write m i place held first (4 * pages + access) h).read j := by
    intro j hj
    unfold add
    dsimp only
    have : ∀ (m : Mem w) (k v : UInt64) (hk : k.toNat < 32), (m.put k v hk).read j = m.read j :=
      fun m k v hk => by rw [Mem.read_put]; exact ite_eq_right (by omega)
    split <;> split <;> simp only [this]
  refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine (partAt_same high j).trans ((partAt_write j).trans ?_)
    simp only [List.length_append, List.length_singleton] at hj
    by_cases e : j = ps.length
    · subst e
      rw [ite_eq_left hi.symm, tag, e0, e1, e2, show (4 * p.pages + access.toNat) / 4 = p.pages by omega,
        show (4 * p.pages + access.toNat) % 4 = access.toNat by omega, e5]
      simp
    · rw [ite_eq_right (by omega), List.getElem_append_left (by omega)]
      exact r.each j (by omega)
  · have : Spec.Loader.stop (ps ++ [p]) = p.stop := by simp [Spec.Loader.stop]
    rw [this, ← stop_]
    unfold add; dsimp only
    split <;> split <;> simp
  · rw [List.any_append]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    have := r.starts
    unfold add; dsimp only
    by_cases c : p.runs a.entry.toNat = true
    · rw [ite_eq_left (runs.mpr c)]
      split <;> simp [c]
    · rw [ite_eq_right fun x => c (runs.mp x)]
      rw [Bool.not_eq_true] at c
      split <;> simp [c, low, this]
  · rw [three]
    have := r.table
    unfold add; dsimp only
    by_cases c : p.gives a.address.toNat a.length.toNat = true
    · have g := gives.mpr c
      rw [ite_eq_left g, ite_eq_left c]
      simp only
      rw [← found g.1]
      simp
    · rw [ite_eq_right fun x => c (gives.mp x), ite_eq_right c, ← this]
      split <;> simp [low]
  · intro j hj h0 h10 h11 h12
    rw [← low j hj]
    unfold add; dsimp only
    split <;> split <;> simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] <;>
      simp [h10, h11, h12]
  · rw [← low 0 (by decide)]
    unfold add; dsimp only
    split <;> split <;> simp
  · unfold add; dsimp only
    split <;> split <;> rfl

/-- The number of a refusal. -/
def status : Refusal → UInt64
  | .foreign => 1
  | .malformed => 2
  | .writableCode => 3
  | .tooMany => 4

theorem section_did (a : Asked) {ps : List Part} (r : Read m a ps) {table i : Nat}
    {header x : UInt64} (hh : header.toNat = table + 40 * i) (hx : x.toNat = ps.length)
    (small : header.toNat < 2 ^ 40) (fits : ps.length < room w) (pages : (m.read 1).toNat ≤ 2 ^ 20)
    (room_ : Spec.Loader.stop ps ≤ (m.read 1).toNat) (zero : m.read 0 = 0) :
    (match Spec.Loader.part t.view table (m.read 1).toNat i (Spec.Loader.stop ps) with
      | .ok p => Read (section_ t header x a.entry a.address a.length m) a (ps ++ [p]) ∧
          (section_ t header x a.entry a.address a.length m).read 0 = 0
      | .error e => (section_ t header x a.entry a.address a.length m).read 0 = status e) ∧
    Kept m (section_ t header x a.entry a.address a.length m) ∧
    (section_ t header x a.entry a.address a.length m).rounds = m.rounds := by
  have off : ∀ k : UInt64, k.toNat < 64 → (header + k).toNat = table + 40 * i + k.toNat := by
    intro k hk; rw [UInt64.toNat_add, hh]; omega
  have num : ∀ k : UInt64, k.toNat < 64 → (load t (header + k)).toNat =
      t.view.little (table + 40 * i + k.toNat) 4 := by
    intro k hk
    have := off k hk
    rw [load_eq t _ (by omega), this]
  have lt := fun k => little_lt t.view 4 k
  have n0 := num 8 (by decide)
  have n1 := num 12 (by decide)
  have n2 := num 16 (by decide)
  have n3 := num 20 (by decide)
  have n4 := num 36 (by decide)
  have b0 := lt (table + 40 * i + 8)
  have b1 := lt (table + 40 * i + 12)
  have b2 := lt (table + 40 * i + 16)
  have b3 := lt (table + 40 * i + 20)
  have b4 := lt (table + 40 * i + 36)
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at n0 n1 n2 n3 n4 b0 b1 b2 b3 b4
  have put0 : ∀ v : UInt64, Kept m (put m 0 v) := fun v j hj h0 _ _ _ => by
    rw [Mem.read_put]; exact ite_eq_right h0
  have c : x < slots w := by rw [slot_lt m, hx]; exact fits
  have ten : word m 10 = m.read 10 := Mem.word_eq ..
  have one : word m 1 = m.read 1 := Mem.word_eq ..
  unfold section_ Spec.Loader.part
  rw [dite_eq_left c]
  dsimp only
  rw [ten, one]
  generalize load t (header + 8) = stated at n0
  generalize load t (header + 12) = at_ at n1
  generalize load t (header + 16) = raw at n2
  generalize load t (header + 20) = place at n3
  generalize load t (header + 36) = flags at n4
  rw [← n0, ← n1, ← n2, ← n3, ← n4]
  rw [← n0] at b0
  rw [← n1] at b1
  rw [← n2] at b2
  rw [← n3] at b3
  rw [← n4] at b4
  have hs : (if stated = 0 then raw else stated).toNat =
      if stated.toNat = 0 then raw.toNat else stated.toNat := by
    by_cases e : stated = 0
    · subst e; simp
    · rw [ite_eq_right e, ite_eq_right fun x => e (UInt64.toNat_inj.mp (x.trans rfl))]
  have hs' : (if stated = 0 then raw else stated).toNat < 4294967296 := by
    rw [hs]; split <;> assumption
  rw [← hs]
  generalize (if stated = 0 then raw else stated) = size at hs'
  have z : size = 0 ↔ size.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  have hg : (if raw ≤ size then raw else size).toNat = min raw.toNat size.toNat := by
    by_cases e : raw ≤ size
    · rw [ite_eq_left e]; rw [UInt64.le_iff_toNat_le] at e; omega
    · rw [ite_eq_right e]; rw [UInt64.le_iff_toNat_le] at e; omega
  rw [← hg]
  have hg' : (if raw ≤ size then raw else size).toNat < 4294967296 := by omega
  generalize (if raw ≤ size then raw else size) = held at hg'
  have zg : held = 0 ↔ held.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  have fw : flags / 2147483648 % 2 = 1 ↔ flags.toNat / 2 ^ 31 % 2 = 1 := by
    rw [← UInt64.toNat_inj]
    simp only [UInt64.toNat_mod, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have fx : flags / 536870912 % 2 = 1 ↔ flags.toNat / 2 ^ 29 % 2 = 1 := by
    rw [← UInt64.toNat_inj]
    simp only [UInt64.toNat_mod, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have hu := up_eq hs'
  have hu' : (up size).toNat ≤ 2 ^ 20 := by rw [hu, Spec.Loader.up]; omega
  have ha : (at_ / 4096).toNat = at_.toNat / 4096 := by simp
  have sum : (at_ / 4096 + up size).toNat = at_.toNat / 4096 + Spec.Loader.up size.toNat := by
    rw [UInt64.toNat_add, ha, hu]; omega
  have psum : (place + held).toNat = place.toNat + held.toNat := by
    rw [UInt64.toNat_add]; omega
  have hst := r.stop
  by_cases s0 : size.toNat = 0
  · rw [ite_eq_left (z.mpr s0), ite_eq_left s0]
    have := add_did (h := c) a r (place := 0) (held := 0) (first := m.read 10) (pages := 0)
      (access := 0) hx (p := ⟨⟨0, 0⟩, Spec.Loader.stop ps, 0, .constants⟩)
      ⟨by simp, by simp, by simp only; omega, by simp⟩ rfl rfl hst rfl (by decide) rfl
    exact ⟨⟨this.1, this.2.2.1.trans zero⟩, this.2.1, this.2.2.2⟩
  · rw [ite_eq_right fun x => s0 (z.mp x), ite_eq_right s0]
    by_cases wx : flags / 2147483648 % 2 = 1 ∧ flags / 536870912 % 2 = 1
    · rw [ite_eq_left wx, ite_eq_left ⟨fw.mp wx.1, fx.mp wx.2⟩]
      exact ⟨by simp [status], put0 _, rfl⟩
    · rw [ite_eq_right wx, ite_eq_right fun x => wx ⟨fw.mpr x.1, fx.mpr x.2⟩]
      have cond : (at_ % 4096 = 0 ∧ m.read 10 ≤ at_ / 4096 ∧ at_ / 4096 + up size ≤ m.read 1 ∧
          (held = 0 ∨ place + held ≤ n)) ↔
          (at_.toNat % 4096 = 0 ∧ Spec.Loader.stop ps ≤ at_.toNat / 4096 ∧
            at_.toNat / 4096 + Spec.Loader.up size.toNat ≤ (m.read 1).toNat ∧
            (held.toNat = 0 ∨ place.toNat + held.toNat ≤ t.view.size)) := by
        rw [← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le,
          UInt64.le_iff_toNat_le, sum, psum, ha, hst, zg]
        simp only [UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        exact Iff.rfl
      by_cases ok : at_ % 4096 = 0 ∧ m.read 10 ≤ at_ / 4096 ∧ at_ / 4096 + up size ≤ m.read 1 ∧
          (held = 0 ∨ place + held ≤ n)
      · rw [ite_eq_left ok, ite_eq_left (cond.mp ok)]
        have ok' := (cond.mp ok).2.2.1
        have := add_did (h := c) a r (place := if held = 0 then 0 else place) (held := held)
          (first := at_ / 4096) (pages := up size)
          (access := if flags / 2147483648 % 2 = 1 then 1
            else if flags / 536870912 % 2 = 1 then 2 else 0) hx
          (p := ⟨if held.toNat = 0 then ⟨0, 0⟩ else ⟨place.toNat, held.toNat⟩, at_.toNat / 4096,
            Spec.Loader.up size.toNat, if flags.toNat / 2 ^ 31 % 2 = 1 then .data
              else if flags.toNat / 2 ^ 29 % 2 = 1 then .code else .constants⟩)
          ⟨by simp only; split <;> simp <;> omega, by simp only; split <;> simp <;> omega,
            by simp only; omega, by simp only; omega⟩
          (by simp only [zg]; split <;> simp)
          (by simp only; split <;> simp_all)
          ha hu (by simp only [fw, fx]; split <;> (try split) <;> decide)
          (by simp only [fw, fx]; split <;> (try split) <;> rfl)
        exact ⟨⟨this.1, this.2.2.1.trans zero⟩, this.2.1, this.2.2.2⟩
      · rw [ite_eq_right ok, ite_eq_right fun x => ok (cond.mpr x)]
        exact ⟨by simp [status], put0 _, rfl⟩

end LeanBoot.Core.Loader
