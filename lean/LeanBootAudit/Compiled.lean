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
* **Nothing in the place of proved code.** `implemented_by` and `extern` have Lean run other code than the
  proofs are about. The first is refused, and the second is but for the C texts that are listed here.
* **No memory or input of its own.** One that a core made would compile to nothing that shows it.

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

/-- A definition whose code is C text. Nothing proves that the text is right, so a change to it must be
made here too, and `scripts/check_memory.py` holds it to its instructions. -/
structure Text where
  /-- The definition. -/
  name : Name
  /-- Its C text. -/
  text : String
  /-- Which parameters it borrows. The memory that a store changes must be its own. -/
  borrows : List Bool
  /-- Whether proofs know nothing of what it answers. -/
  isOpaque : Bool := false

/-- The trusted loads and the store. -/
def loadsAndStores : List Text :=
  [⟨``Core.Input.get, "((uint64_t)((uint8_t const *)#2)[#3])", [false, false, false, false], false⟩,
   ⟨``Core.Mem.get, "((uint64_t const *)#2)[#3]", [false, true, false, false], false⟩,
   ⟨``Core.Mem.set, "(((uint64_t *)#2)[#3] = #4, #2)", [false, false, false, false, false], false⟩]

/-- Those of Cada, whose heap is linked too. The last one is a guess that Cada's code checks. -/
def cadaTexts : List Text :=
  [⟨``Cada.Core.Mem.get, "((uint64_t const *)#1)[#2]", [true, false, false], false⟩,
   ⟨``Cada.Core.Mem.set, "(((uint64_t *)#1)[#2] = #3, #1)", [false, false, false, false], false⟩,
   ⟨``Cada.Core.guess, "((uint64_t)__builtin_ctzg((uint64_t)#1, 64))", [false], true⟩]

/-- The names of the trusted loads and the store. -/
def primitives : List Name := loadsAndStores.map (·.name)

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
def plantedPeek {w : UInt64} (m : Core.Mem w) : UInt64 := m.words.size.toUInt64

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
    (``plantedPeek, "unknown primitive"), (``plantedCount, "unknown primitive"),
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

/-! ## Code that stands in for the proved code

`implemented_by` has Lean compile another function than the one that the proofs are about, with nothing to
show that they agree. `extern` does the same with a text or a symbol. -/

/-- Whether Lean made `f` with a type, to say which constructor a value has. It gives each a faster form. -/
def isConstructorIndex (env : Environment) (f : Name) : Bool :=
  match f with
  | .str type "ctorIdx" => (env.find? type).any (·.isInductive)
  | _ => false

/-- How a definition differs from the text that is listed for it, if it does. -/
def textFault? (env : Environment) (f : Name) (listed : Text) : Option String :=
  match findEnvDecl env f, getExternAttrData? env f with
  | some (.extern (xs := xs) ..), some data =>
    if data.entries != [.inline `c listed.text] then some s!"{f} does not have the C text listed for {listed.name}"
    else if xs.toList.map (·.borrow) != listed.borrows then some s!"{f} does not borrow as listed for {listed.name}"
    else if ((env.find? f).any (· matches .opaqueInfo _)) != listed.isOpaque then
      some s!"{f} should be opaque exactly if {listed.name} is listed so"
    else none
  | _, _ => some s!"{f} has no C text"

/-- Why something else runs in the place of a declaration, if it does. -/
def replaced? (env : Environment) (f : Name) : Option String :=
  if let some other := Compiler.getImplementedBy? env f then
    if isConstructorIndex env f && other == f ++ `_impl then none
    else some s!"{f} runs {other} in its place"
  else if (getExternAttrData? env f).isSome then
    match (loadsAndStores ++ cadaTexts).find? (·.name == f) with
    | some listed => textFault? env f listed
    | none => some s!"{f} is `extern`, and not on the list"
  else none

/-- What runs in the place of the next one. -/
def plantedOther (v : UInt64) : UInt64 := v + 1

/-- Says one thing and runs another. -/
@[implemented_by plantedOther] def plantedReplaced (v : UInt64) : UInt64 := v

/-- Runs another function by its symbol. -/
@[extern "lean_boot_tree_size"] def plantedSymbol (v : UInt64) : UInt64 := v

/-- Stores something else. -/
@[extern c inline "(((uint64_t *)#2)[#3] = #4 + 1, #2)"]
def plantedText {w : UInt64} (m : Core.Mem w) (i v : UInt64) (h : i.toNat < w.toNat) : Core.Mem w := m.set i v h

/-- Changes memory that is not its own. -/
@[extern c inline "(((uint64_t *)#2)[#3] = #4, #2)"]
def plantedBorrow {w : UInt64} (m : @& Core.Mem w) (i v : UInt64) (h : i.toNat < w.toNat) : Core.Mem w :=
  m.set i v h

/-- A guess that proofs believe to be 0. -/
@[extern c inline "((uint64_t)__builtin_ctzg((uint64_t)#1, 64))"]
def plantedKnown (_ : UInt64) : UInt64 := 0

run_cmd do
  let env ← getEnv
  for f in [``plantedReplaced, ``plantedSymbol] do
    if (replaced? env f).isNone then
      throwError "the audit does not see that something else runs in the place of {f}"
  for (f, name, why) in [(``plantedText, ``Core.Mem.set, "the C text"), (``plantedBorrow, ``Core.Mem.set, "borrow"),
      (``plantedKnown, ``Cada.Core.guess, "opaque")] do
    let some listed := (loadsAndStores ++ cadaTexts).find? (·.name == name) | throwError "{name} is not listed"
    unless ((textFault? env f listed).any fun said => (said.splitOn why).length > 1) do
      throwError "the audit takes {f} for {name}"
  let mut wrong : Array String := #[]
  let mut read : Nat := 0
  let mut seen : NameSet := {}
  for h : i in [0:env.header.moduleNames.size] do
    unless libraries.contains env.header.moduleNames[i].getRoot do continue
    for f in env.header.moduleData[i]!.constNames do
      read := read + 1
      if (getExternAttrData? env f).isSome then seen := seen.insert f
      if let some reason := replaced? env f then wrong := wrong.push reason
  if read == 0 then throwError "no declaration found: the audit read nothing"
  for listed in loadsAndStores ++ cadaTexts do
    unless seen.contains listed.name do wrong := wrong.push s!"{listed.name} is listed, and has no C text"
  unless wrong.isEmpty do
    throwError m!"compiled-core audit failed:\n{"\n".intercalate wrong.toList}"
  logInfo m!"compiled-core audit: nothing runs in the place of {read} declarations but {seen.size} listed C texts"

/-! ## Who makes a memory or an input

An input is an address when it runs, and a memory is one with an owner. Lean drops the rest. So a core that made
one, or took one apart, could say what it likes of its contents or its count of rounds, and the audits above
would not see it. -/

/-- What stands for the caller's memory. -/
def models : List Name := [``Core.Mem, ``Core.Input]

/-- What a core may call in the memory's unit to get one of these. Each says in the model what it does
when it runs. -/
def givers : List Name :=
  [``Core.Mem.set, ``Core.Mem.put, ``Core.Mem.tick, ``Core.loop]

/-- What gives back what one of these is when it runs. -/
def insides : List Name := [``Core.Input.address, ``Core.Mem.words]

/-- The declarations of the memory's unit that no core may use: those that give back one of these, those that
give back what it is when it runs, and those that take one apart in a `match`. A constructor is one of them. -/
def makers (env : Environment) : CoreM NameSet := do
  let mut found : NameSet := .ofList insides
  for h : i in [0:env.header.moduleNames.size] do
    unless (`LeanBoot.Memory).isPrefixOf env.header.moduleNames[i] do continue
    for f in env.header.moduleData[i]!.constNames do
      if givers.contains f then continue
      let some info := env.find? f | throwError "{f} is not in the environment"
      let gives ← Meta.MetaM.run' <| Meta.forallTelescopeReducing info.type fun _ result =>
        return models.any result.getAppFn.isConstOf
      let opens := models.contains f.getPrefix && (isAuxRecursor env f || info matches .recInfo _)
      if gives || opens then found := found.insert f
  return found

/-- The makers that a declaration uses. A field can also stand in a term by its number, and Lean makes a function
out of a `match`, which another module can have as well. -/
partial def makersIn (env : Environment) (makers : NameSet) (info : ConstantInfo) : List Name :=
  let byNumber := models.filter fun type =>
    (info.value? (allowOpaque := true)).any fun value =>
      (value.find? fun | .proj t .. => t == type | _ => false).isSome
  let used := info.getUsedConstantsAsSet.toList
  let inMatches := (used.filter (Meta.isMatcherCore env)).flatMap fun f =>
    ((env.find? f).map (makersIn env makers)).getD []
  byNumber ++ used.filter makers.contains ++ inMatches

/-- Says that no loop has used a memory. -/
def plantedCountOfRounds {w : UInt64} (m : Core.Mem w) : Core.Mem w := { m with isRounds := (0 = ·), one := ⟨0, rfl⟩ }

/-- Says that the bytes of an input are one place further on. -/
def plantedInput {n : UInt64} (t : Core.Input n) : Core.Input n := { t with address := t.address + 1 }

/-- Decides by an address. -/
def plantedAddress {n : UInt64} (t : Core.Input n) : UInt64 := t.address

/-- The same with a `match`. -/
def plantedMatch {n : UInt64} (t : Core.Input n) : UInt64 := match t with | ⟨address, _, _⟩ => address

run_cmd do
  let env ← getEnv
  let makers ← liftCoreM (makers env)
  for needed in [``Core.Mem.mk, ``Core.Mem.holding, ``Core.Mem.casesOn, ``Core.Input.mk, ``Core.Input.holding,
      ``Core.Input.casesOn, ``Core.Sizes.mem] do
    unless makers.contains needed do throwError "{needed} is not among what makes a memory or an input"
  for f in [``plantedCountOfRounds, ``plantedInput, ``plantedAddress, ``plantedMatch] do
    unless (env.find? f).any fun info => !(makersIn env makers info).isEmpty do
      throwError "the audit does not see that {f} makes a memory or an input, or opens one"
  let mut wrong : Array String := #[]
  let mut read : Nat := 0
  for h : i in [0:env.header.moduleNames.size] do
    let module := env.header.moduleNames[i]
    unless role? module == some .impl && module.getRoot == `LeanBoot && !(`LeanBoot.Memory).isPrefixOf module do continue
    for info in env.header.moduleData[i]!.constants do
      read := read + 1
      for f in makersIn env makers info do
        wrong := wrong.push s!"{info.name} uses {f}, which only the memory's unit may"
  if read == 0 then throwError "no core found: the audit read nothing"
  unless wrong.isEmpty do
    throwError m!"compiled-core audit failed:\n{"\n".intercalate wrong.toList}"
  logInfo m!"compiled-core audit: none of {read} declarations of cores makes a memory or an input, or opens one"

end LeanBootAudit
