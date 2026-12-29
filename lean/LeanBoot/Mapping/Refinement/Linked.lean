-- SPDX-License-Identifier: MIT
import LeanBoot.Mapping.Refinement.Acts

/-!
# Page mapping: the linked calls

The linked calls beside the specification, after any calls before them.
-/

namespace LeanBoot.Core.Mapping

open LeanBoot.Mapping LeanBoot.Spec.Mapping

/-! ## Beside the specification -/

/-- How much memory the firmware keeps for the tables. -/
structure Sizes where
  /-- In words. -/
  words : UInt64
  /-- There is room for one table, all ranges of RAM and the rows. -/
  enough : 2048 ≤ words.toNat

/-- The words before anything was done. -/
def Sizes.mem (c : Sizes) (earlier : Nat → UInt64) : Mem c.words :=
  .holding (Array.ofFn fun i : Fin c.words.toNat => earlier i) (by simp) (by have := c.enough; omega)

/-- What was done with the words so far. -/
structure Life where
  /-- What they held before. -/
  earlier : Nat → UInt64
  /-- What the first call was given. -/
  parts : Parts
  /-- The calls since then. -/
  acts : List Act

/-- The words after all the calls, each followed by what is left to the caller. -/
noncomputable def Life.now (l : Life) (c : Sizes) : Mem c.words :=
  l.acts.foldl (fun m a => carry (a.run m)) (l.parts.begin (c.mem l.earlier))

/-- The state that they should lead to. -/
def Life.leads (l : Life) (room : Nat) : State :=
  l.acts.foldl (Act.next room) (fresh l.parts.base.toNat l.parts.layout)

theorem acts_right {w : UInt64} {base : Nat} (l : List Act) : ∀ {m : Mem w} {s : State} {h},
    Holding m base s h →
    ∃ h', Holding (l.foldl (fun m a => carry (a.run m)) m) base (l.foldl (Act.next (room w)) s) h' := by
  induction l with
  | nil => exact fun k => ⟨_, k⟩
  | cons a l ih => exact fun k => ih (a.did k).holding

theorem Life.right (l : Life) (c : Sizes) :
    ∃ h, Holding (l.now c) l.parts.base.toNat (l.leads (room c.words)) h :=
  acts_right _ (start_did c.enough _ _).1

/-- What the processor finds for each address. -/
noncomputable def seen {w : UInt64} (m : Mem w) (base : Nat) (address : Nat) : Walk :=
  walk (memoryOf base m) (base + 12288) address

/-- What it should find. -/
def shows (s : State) (address : Nat) : Walk := (s.access (address / 4096)).shown address

/-- The eight linked calls after the first: one more of them after a whole life. Compared are what
the caller reads, and what the processor finds for every address once the new tables are joined. -/
noncomputable def caller : LeanBoot.Core Sizes (Life × Act) ((UInt64 ⊕ Bool) × (Nat → Walk)) where
  specification c x := (x.2.right (room c.words) (x.1.leads (room c.words)),
    shows (x.2.next (room c.words) (x.1.leads (room c.words))))
  running c x := (x.2.reads (x.2.run (x.1.now c)),
    seen (carry (x.2.run (x.1.now c))) x.1.parts.base.toNat)
  rounds c x := (x.2.run (x.1.now c)).rounds - (x.1.now c).rounds
  budget _ := 647722

/-- The linked call `lean_boot_mapping_start`, whatever the words held. -/
noncomputable def starter : LeanBoot.Core Sizes ((Nat → UInt64) × Parts) (UInt64 × (Nat → Walk)) where
  specification _ _ := (0, fun _ => .fault)
  running c x := ((x.2.begin (c.mem x.1)).read 0, seen (x.2.begin (c.mem x.1)) x.2.base.toNat)
  rounds c x := (x.2.begin (c.mem x.1)).rounds
  budget _ := 512

theorem caller_kept : caller.Promise where
  equal c x := by
    obtain ⟨h, k⟩ := x.1.right c
    have d := x.2.did k
    exact Prod.ext d.reads (funext d.holding.finds)
  bounded c x := by
    obtain ⟨h, k⟩ := x.1.right c
    have := (x.2.did k).rounds
    simp only [caller]; omega

theorem starter_kept : starter.Promise where
  equal c x := by
    obtain ⟨k, z, -⟩ := start_did c.enough x.2 (c.mem x.1)
    exact Prod.ext z (funext k.finds)
  bounded c x := by
    obtain ⟨-, -, r⟩ := start_did c.enough x.2 (c.mem x.1)
    rw [Sizes.mem, Mem.rounds_holding, Nat.zero_add] at r
    exact Nat.le_of_eq r

end LeanBoot.Core.Mapping
