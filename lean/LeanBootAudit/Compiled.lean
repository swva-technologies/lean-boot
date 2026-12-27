-- SPDX-License-Identifier: MIT
import Lean
import LeanBoot
import LeanBootAudit.Layout

/-!
# Audit of what the cores compile to

Elaborating this file fails unless every function that an exported core can reach is
compiled to machine-word arithmetic, loads and stores of the caller's memory, and calls
to other such functions. It reads the form Lean's compiler turns into C, which names
every allocation, closure, boxed value and change of a reference count. None is
allowed, and anything this file does not recognise is refused:

* **No allocation, no second reference.** So a store in place is what Lean says it is.
* **No constant.** Lean computes one in a module initialiser. That never runs in a linked
  core, which would read 0.
* **No recursion but the shared loop.** `LeanBoot.Core.loop` counts its rounds, so no work
  that grows with the input escapes the count.
* **Nothing from outside an `Impl` file.** Every compiled definition that a core is made of is
  in one, so what a core runs is never a specification or part of a proof.

It starts from the exported functions, since nothing else is linked: the build links
each core by itself and drops the rest.
-/

namespace LeanBootAudit

open LeanBoot
open Lean Elab Command IR

/-- Why an expression may not be in a core, if it may not. -/
def refusedExpr? (allowed : Name → Bool) : IR.Expr → Option String
  | .fap f _ => if allowed f then none else some s!"calls {f}"
  | .lit (.num _) => none
  | .lit (.str _) => some "holds a string"
  | .ctor .. | .reuse .. => some "builds an object"
  | .reset .. | .isShared _ => some "asks for a reference count"
  | .proj .. | .uproj .. | .sproj .. => some "reads a field of an object"
  | .pap .. => some "builds a closure"
  | .ap .. => some "calls a closure"
  | .box .. | .unbox _ => some "boxes a value"

/-- Everything a function's body may not contain but does. -/
partial def refusedIn (allowed : Name → Bool) : FnBody → List String
  | .vdecl _ _ e b => (refusedExpr? allowed e).toList ++ refusedIn allowed b
  | .jdecl _ _ v b => refusedIn allowed v ++ refusedIn allowed b
  | .case _ _ _ alts => alts.toList.flatMap fun
    | .ctor _ b | .default b => refusedIn allowed b
  | .ret _ | .jmp .. | .unreachable => []
  | .inc .. | .dec .. | .del .. => ["changes a reference count"]
  | .set .. | .setTag .. | .uset .. | .sset .. => ["writes to an object"]

/-- The functions a body calls. -/
partial def callsIn : FnBody → List Name
  | .vdecl _ _ (.fap f _) b => f :: callsIn b
  | .vdecl _ _ _ b => callsIn b
  | .jdecl _ _ v b => callsIn v ++ callsIn b
  | .case _ _ _ alts => alts.toList.flatMap fun
    | .ctor _ b | .default b => callsIn b
  | _ => []

/-- The machine-word operations a core may use. Conversions to and from unbounded
numbers are left out, because a large one is an object. A quotient or remainder is C's
own, after a test for zero. -/
def wordOperations : List Name :=
  [``UInt64.add, ``UInt64.sub, ``UInt64.mul, ``UInt64.div, ``UInt64.mod,
   ``UInt64.land, ``UInt64.lor, ``UInt64.xor, ``UInt64.shiftLeft, ``UInt64.shiftRight,
   ``UInt64.decEq, ``UInt64.decLt, ``UInt64.decLe,
   ``UInt64.toUInt32, ``UInt32.toUInt64, ``UInt32.add, ``UInt32.land, ``UInt32.lor, ``UInt32.xor,
   ``UInt32.shiftLeft, ``UInt32.shiftRight]

/-- The trusted loads and stores. -/
def primitives : List Name :=
  [``Core.Input.get, ``Core.Mem.get, ``Core.Mem.set, ``Core.Mem.tick, ``Core.Mem.after]

/-- The functions a compiled one calls that are neither of these. -/
def calls (env : Environment) (f : Name) : List Name :=
  match findEnvDecl env f with
  | some (.fdecl (body := b) ..) =>
    (callsIn b).eraseDups.filter fun g => !(wordOperations ++ primitives).contains g
  | _ => []

/-- Everything reachable from some functions by calls. -/
partial def reach (env : Environment) (from_ : List Name) (seen : NameSet := {}) : NameSet :=
  from_.foldl (fun seen f =>
    if seen.contains f then seen else reach env (calls env f) (seen.insert f)) seen

/-- A name Lean gives to the shared loop with one core's round built in. -/
def isSharedLoop : Name → Bool
  | .str f s => s.startsWith "_at_" || s.startsWith "spec_" || s == "_redArg" ||
      f == ``Core && s == "loop" || isSharedLoop f
  | .num f _ => isSharedLoop f
  | .anonymous => false

/-- What is wrong with the compiled functions reachable from some functions. -/
def judge (env : Environment) (exported : List Name) : Nat × List String :=
  let core := reach env exported
  let allowed := fun f : Name => core.contains f || (wordOperations ++ primitives).contains f
  let wrong := core.toList.flatMap fun f =>
    let shape := match findEnvDecl env f with
      | some (.fdecl (xs := xs) (body := b) ..) =>
        (if xs.isEmpty then ["is a constant, set only by Lean's initialiser"] else []) ++
          refusedIn allowed b
      | some (.extern ..) => ["is an unknown primitive"]
      | none => ["has no compiled form"]
    let again := (reach env (calls env f)).contains f &&
      !((``Core.loop).isPrefixOf f && isSharedLoop f)
    (shape ++ if again then ["recurses, but not by the shared loop"] else []).map (s!"{f} {·}")
  (core.size, wrong)

/-- The module that holds each compiled function of this project. -/
def homes (env : Environment) : NameMap Name := Id.run do
  let mut found := {}
  for h : i in [0:env.header.moduleNames.size] do
    let module := env.header.moduleNames[i]
    if module.getRoot == `LeanBoot then
      for d in declMapExt.getModuleIREntries env i ++ declMapExt.getModuleEntries env i do
        found := found.insert d.name module
  return found

/-- The definitions that a definition is made of, itself included, without going into
proofs. The compiler writes a small one out where it is used, so its compiled form does not name it. -/
partial def parts (env : Environment) (seen : NameSet) (f : Name) : NameSet :=
  if seen.contains f then seen else
    match env.find? f with
    | some (.defnInfo d) => d.value.getUsedConstants.foldl (parts env) (seen.insert f)
    | _ => seen

/-- The compiled functions that some exported ones run or are made of, and that are of this
project but not in an `Impl` file. -/
def misplaced (env : Environment) (exported : List Name) : List String :=
  let homes := homes env
  let run := (reach env exported).toList.map fun f => (f, homes.find? f)
  let made := (exported.foldl (parts env) {}).toList.filterMap fun f => (homes.find? f).map ((f, some ·))
  (run ++ made).eraseDups.filterMap fun (f, home) =>
    if home.bind role? == some .impl then none
    else some s!"{f} is linked, and is in {home.getD .anonymous}, not in an `Impl` file"

/-- Builds a list cell. -/
def plantedCell (x : UInt64) : List UInt64 := [x]

/-- Keeps a second reference to the memory it changes. -/
def plantedShare {w : UInt64} (m : Core.Mem w) : Core.Mem w × Core.Mem w := (m, m.put 0 1)

/-- Reads the memory other than by a load. -/
def plantedPeek {w : UInt64} (m : Core.Mem w) : Array UInt64 := m.words.push 0

/-- Counts without bound. -/
def plantedCount (x : UInt64) : Nat := x.toNat

/-- A table that Lean fills when a program starts. -/
def plantedTable : UInt64 := (List.range 9).foldl (fun a b => a * 3 + b.toUInt64) 1

/-- Uses it. -/
def plantedConstant (x : UInt64) : UInt64 := x + plantedTable

/-- Goes round without counting. -/
def plantedRecursion {w : UInt64} (m : Core.Mem w) (x : UInt64) : Core.Mem w :=
  if _h : x = 0 then m else plantedRecursion (m.put 0 x) (x / 2)
termination_by x.toNat
decreasing_by
  have : x.toNat ≠ 0 := fun e => _h (UInt64.toNat_inj.mp e)
  simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

-- The audit refuses each planted function for its own reason, so it can refuse.
run_cmd do
  let env ← getEnv
  let planted := [(``plantedCell, "builds an object"), (``plantedShare, "reference count"),
    (``plantedPeek, "reads a field"), (``plantedCount, "unknown primitive"),
    (``plantedConstant, "is a constant"), (``plantedRecursion, "recurses")]
  for (f, why) in planted do
    unless (judge env [f]).2.any fun said => (said.splitOn why).length > 1 do
      throwError m!"the audit does not refuse {f}: {(judge env [f]).2}"
  logInfo m!"compiled-core audit: {planted.length} planted functions refused"

run_cmd do
  let env ← getEnv
  let mut exported : List Name := []
  for h : i in [0:env.header.moduleNames.size] do
    if (`LeanBoot).isPrefixOf env.header.moduleNames[i] then
      for decl in env.header.moduleData[i]!.constNames do
        if isExport env decl then exported := decl :: exported
  if exported.isEmpty then throwError "no exported core found: the audit read nothing"
  let (size, wrong) := judge env exported
  let wrong := wrong ++ misplaced env exported
  unless wrong.isEmpty do
    throwError m!"compiled-core audit failed:\n{"\n".intercalate wrong}"
  logInfo m!"compiled-core audit: {exported.length} exported calls reach {size} functions, \
    all in `Impl` files, with no allocation, no reference count and no loop but the shared one"

end LeanBootAudit
