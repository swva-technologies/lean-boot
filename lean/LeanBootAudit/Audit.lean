-- SPDX-License-Identifier: MIT
import Lean
import LeanBoot
import LeanBootAudit.Layout

/-!
# Audit

Elaborating this file fails unless all of this holds, read from Lean's own
environment and never from source text:

* **Axioms.** Every declaration in a `LeanBoot` module rests on `propext`,
  `Classical.choice` and `Quot.sound` at most. That rules out `sorry`, a stray
  `axiom` and `native_decide`.
* **Imports.** Everything a `LeanBoot` module reaches is `Init`, `Std` or `LeanBoot`.
* **Layout.** Every module has a role by `LeanBootAudit.Layout`, and imports only what its
  role may. So a specification rests on no code and no proof, and nothing but `Theorems` rests
  on `Theorems`. A file beside a directory of its name only imports what is in there.
* **Promises.** Their statements import nothing of this project.
* **Kept promises.** A theorem in `Promises/Theorems.lean` that concludes a promise assumes
  nothing, and what it is about is built from code in an `Impl` file. So neither a promise
  taken as a hypothesis nor a stand-in for a core counts as kept.
* **Coverage.** Every file under `lean/LeanBoot/` is a module this audit loaded.

It also reports how many linked calls keep `Core.Promise`, which each one owes, and which
of the other lists are kept.
`scripts/check.sh` elaborates it every time, since a cached build would not notice a
new file that nothing imports.
-/

namespace LeanBootAudit

open Lean Elab Command

/-- The axioms a proof may rest on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The module a source path under `root` names. -/
def moduleOfPath (root path : System.FilePath) : Name :=
  ((path.withExtension "").components.drop root.components.length).foldl
    (fun n c => .str n c) .anonymous

/-- What a statement is about, past everything it is stated for. -/
partial def subject : Expr → Name
  | .forallE _ _ b _ => subject b
  | .mdata _ e => subject e
  | e => e.getAppFn.constName?.getD .anonymous

/-- Whether a name ends as the name of a list of promises does. -/
def isPromiseName : Name → Bool
  | .str _ s => s.endsWith "Promise"
  | _ => false

/-- Whether a declaration is built from one in an `Impl` file, looking through every
 `LeanBoot` declaration it uses. -/
partial def usesCore (env : Environment) (decl : Name) : StateM NameSet Bool := do
  if (← get).contains decl then return false
  modify (·.insert decl)
  let some idx := env.getModuleIdxFor? decl | return false
  let home := env.header.moduleNames[idx]!
  unless home.getRoot == `LeanBoot do return false
  if role? home == some .impl then return true
  let some value := (env.find? decl).bind (·.value?) | return false
  value.getUsedConstants.anyM (usesCore env)

/-- Whether an argument of a promise is built from a running core. -/
def isAboutCore (env : Environment) (type : Expr) : Bool :=
  let search : StateM NameSet Bool :=
    type.getAppArgs.anyM fun a => a.getUsedConstants.anyM (usesCore env)
  (search.run {}).1

/-- Visits a declaration and all it is built from, each once, and notes the axioms among them. It
reads the statements and the proofs themselves, and not the lists of axioms that Lean stores in
its compiled files. -/
partial def gatherAxioms (env : Environment) (decl : Name) : StateM (NameSet × NameSet) Unit := do
  if (← get).1.contains decl then return
  modify fun (seen, axioms) => (seen.insert decl, axioms)
  -- What cannot be read counts as an axiom.
  let some info := env.find? decl
    | modify fun (seen, axioms) => (seen, axioms.insert decl)
  if info matches .axiomInfo _ then
    modify fun (seen, axioms) => (seen, axioms.insert decl)
  info.type.getUsedConstants.forM (gatherAxioms env)
  if let some value := info.value? (allowOpaque := true) then
    value.getUsedConstants.forM (gatherAxioms env)
  if let .inductInfo i := info then i.ctors.forM (gatherAxioms env)

run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut violations : Array String := #[]
  -- Modules come after everything they import, so walking backwards meets every
  -- importer before what it imports.
  let mut reached : NameSet := {}
  let mut decls : Array Name := #[]
  let mut promised : Array Name := #[]
  let mut kept : NameSet := {}
  let mut cores := 0
  for i in (List.range names.size).reverse do
    let name := names[i]!
    let data := env.header.moduleData[i]!
    if name == `LeanBoot.Promises.Theorems then
      for decl in data.constNames do
        if let some (.thmInfo t) := env.find? decl then
          let about := subject t.type
          unless isPromiseName about do continue
          let type := t.type.consumeMData
          if type.isForall then
            violations := violations.push s!"{decl} concludes a promise from an assumption"
          else if !isAboutCore env type then
            violations := violations.push s!"{decl} is not about a running core"
          else if about == ``LeanBoot.Core.Promise then cores := cores + 1
          else kept := kept.insert about
    let mine := name.getRoot == `LeanBoot
    unless mine || reached.contains name do continue
    for imp in data.imports do
      reached := reached.insert imp.module
    unless [`Init, `Std, `LeanBoot].contains name.getRoot do
      violations := violations.push s!"{name} is reachable from LeanBoot"
    unless mine do continue
    decls := decls ++ data.constNames
    if name == `LeanBoot.Promises.Spec then
      promised := data.constNames.filter fun n =>
        isPromiseName n && isStructure env n && n != ``LeanBoot.Core.Promise
    if (role? name).isNone then
      violations := violations.push s!"{name} is outside the layout"
      continue
    for imp in data.imports do
      if imp.module.getRoot == `LeanBoot && !mayImport name imp.module then
        violations := violations.push s!"{name} may not import {imp.module}"
      if imp.module.getRoot == `LeanBoot && name == `LeanBoot.Promises.Spec then
        violations := violations.push s!"the promises rest on {imp.module}"
    if (oldUnit? name).isNone && name != `LeanBoot && names.any (·.getPrefix == name) then
      unless data.constNames.isEmpty && data.imports.all (fun i => i.module == `Init || i.module.getPrefix == name) do
        violations := violations.push s!"{name} has a directory, and does more than import what is in there"
  for unit in notMoved do
    unless names.any (oldUnit? · == some unit) do
      violations := violations.push s!"{unit} has moved, and is still on the list of those that have not"
  -- One traversal shared by all declarations; only if it meets a forbidden axiom
  -- is each declaration asked on its own, to name the culprits.
  let (_, _, found) := (decls.forM (gatherAxioms env)).run ({}, {})
  let clean := found.all allowedAxioms.contains
  -- What a declaration without a forbidden axiom rests on has none either, and is not visited again.
  let mut good : NameSet := {}
  for decl in decls do
    if let some (.axiomInfo _) := env.find? decl then
      violations := violations.push s!"{decl} is an axiom declaration"
    unless clean do
      let (_, seen, found) := (gatherAxioms env decl).run (good, {})
      let forbidden := found.toList.filter (!allowedAxioms.contains ·)
      if forbidden.isEmpty then good := seen
      for ax in forbidden do
        violations := violations.push s!"{decl} depends on {ax}"
  if promised.isEmpty then
    violations := violations.push "no promises found: the audit read nothing"
  let src : System.FilePath := "lean"
  for file in (← System.FilePath.walkDir (src / "LeanBoot")).filter (·.extension == some "lean") do
    unless names.contains (moduleOfPath src file) do
      violations := violations.push s!"{file} is not imported from LeanBoot.lean"
  unless violations.isEmpty do
    throwError m!"LeanBoot audit failed:\n{"\n".intercalate violations.toList}"
  let isOpen := promised.filter fun p => !kept.contains p
  logInfo m!"LeanBoot audit: {decls.size} declarations, standard axioms and imports only; \
    `Core.Promise` kept by {cores} linked calls; {promised.size - isOpen.size} of {promised.size} other lists of promises kept, open: {isOpen.toList}"

end LeanBootAudit
