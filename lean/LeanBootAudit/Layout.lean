-- SPDX-License-Identifier: MIT
import Lean

/-!
# The layout: which file holds what, and what it may import

`lean/LeanBoot/` has one directory for each unit, a thing that is specified. A unit has up to
four files, and each has one role:

* `Spec.lean` has the definitions and the statements. It imports only specifications.
* `Impl.lean` is the code that runs. It imports anything but `Theorems`.
* `Refinement.lean` proves that the two agree. It imports anything but `Theorems`.
* `Theorems.lean` has all else that is proved. It imports anything.

A long file is a directory of the same name, and the file beside it only imports what is in
there. The two audits read the roles from here.
-/

namespace LeanBootAudit

open Lean

/-- What a module is for. -/
inductive Role where
  /-- What the code must do. -/
  | spec
  /-- The code that runs. -/
  | impl
  /-- The proof that the code does it. -/
  | refinement
  /-- Everything else that is proved. -/
  | theorems
  deriving BEq

/-- The units whose files are still in the directories `Spec`, `Core` and `Refinement`. One
goes when its files move, and none is ever added. -/
def notMoved : List Name :=
  [`BootOrder, `DeviceTree, `Devices, `Fat, `Handles, `Hii, `LoadOption, `Loader, `Mapping,
   `MemoryMap, `Names, `Partition, `Variables, `Virtqueue]

/-- The unit of a module that has not moved, if it is one. -/
def oldUnit? (module : Name) : Option Name :=
  match module.components with
  | `LeanBoot :: layer :: unit :: _ =>
    if [`Spec, `Core, `Refinement].contains layer && notMoved.contains unit then some unit else none
  | _ => none

/-- The role of a `LeanBoot` module, or `none` outside the layout. The root imports every
module, as only `Theorems` may. -/
def role? (module : Name) : Option Role :=
  match module.components with
  | [`LeanBoot] => some .theorems
  | `LeanBoot :: first :: second :: rest =>
    if [`Spec, `Core, `Refinement].contains first then
      if !notMoved.contains second then none
      else some (if first == `Spec then .spec else if first == `Core then .impl else .refinement)
    else if rest.length > 1 then none
    else match second with
      | `Spec => some .spec
      | `Impl => some .impl
      | `Refinement => some .refinement
      | `Theorems => some .theorems
      | _ => none
  | _ => none

/-- Whether one module may import another by their roles. An old proof file may still hold what
belongs in `Theorems`, so it imports as one. -/
def mayImport (module imported : Name) : Bool :=
  match role? module, role? imported with
  | some .spec, some r => r == .spec
  | some .theorems, some _ => true
  | some r, some .theorems => r == .refinement && (oldUnit? module).isSome
  | some _, some _ => true
  | _, _ => false

end LeanBootAudit
