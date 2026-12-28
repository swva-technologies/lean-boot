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

The libraries of Cada and Lean-sha256 are laid out in the same way, and a unit here may rest on them by the same
roles.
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

/-- The libraries that are laid out so: this one, and those it may rest on. -/
def libraries : List Name := [`LeanBoot, `Cada, `LeanSha256]

/-- The role of a module of one of them, or `none` outside the layout. The root imports every
module, as only `Theorems` may. -/
def role? (module : Name) : Option Role :=
  match module.components with
  | [`LeanBoot] => some .theorems
  | library :: _unit :: file :: rest =>
    if !libraries.contains library || rest.length > 1 then none
    else match file with
      | `Spec => some .spec
      | `Impl => some .impl
      | `Refinement => some .refinement
      | `Theorems => some .theorems
      | _ => none
  | _ => none

/-- Whether one module may import another, by their roles. -/
def mayImport (module imported : Name) : Bool :=
  match role? module, role? imported with
  | some .spec, some r => r == .spec
  | some .theorems, some _ => true
  | some _, some r => r != .theorems
  | _, _ => false

end LeanBootAudit
