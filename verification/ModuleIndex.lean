module

import Lean.Environment

/-!
List every constant in the selected compiled modules, including generated
and private declarations. The project auditor also checks the editor index,
which need not contain every source declaration.
-/

open Lean

public def main (args : List String) : IO Unit := do
  let root :: rest := args | throw (IO.userError "Expected a root module")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := root.toName}] {}
  let wanted := (root :: rest).map String.toName
  for mod in wanted do
    let some idx := env.getModuleIdx? mod | throw (IO.userError s!"Missing module {mod}")
    for name in env.header.moduleData[idx.toNat]!.constNames do
      IO.println s!"{mod}\t{name.toString (escape := false)}"
