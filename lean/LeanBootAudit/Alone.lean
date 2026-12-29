-- SPDX-License-Identifier: MIT
import Lean
import LeanBoot
import LeanBootAudit.Layout

/-!
# Each trusted C text as a function of its own

For each definition of this project, or of a library that it links, whose code is C text, this makes a function
that does nothing but call it. Lean writes the C of these functions as it writes that of a core, with the text and
the types that a core gets. `scripts/check_memory.py` compiles them and compares each with the instructions that it
must be.

The list comes from Lean's environment, so a new C text is on it without being named here. Nothing links these
functions. The method is that of Lean-gz.
-/

namespace LeanBootAudit

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut made : Nat := 0
  for h : i in [0:env.header.moduleNames.size] do
    unless libraries.contains env.header.moduleNames[i].getRoot do continue
    for f in env.header.moduleData[i]!.constNames do
      unless (getExternAttrData? env f).isSome do continue
      let some info := env.find? f | throwError "{f} is not in the environment"
      let alone := `LeanBootAudit.Alone ++ privateToUserName f
      made := made + 1
      liftCoreM do
        let call ← Meta.MetaM.run' <| Meta.etaExpand (.const f (info.levelParams.map .param))
        addAndCompile <| .defnDecl
          { name := alone, levelParams := info.levelParams, type := info.type, value := call
            hints := .abbrev, safety := .safe }
  if made == 0 then throwError "no C text found: the search read nothing"
  logInfo m!"C texts: {made} functions made"

end LeanBootAudit
