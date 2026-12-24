module

import Lean.Data.Json

/-! Read Lean's declaration index. This program only handles JSON files. -/

public def main (files : List String) : IO Unit := do
  let mut names : Array String := #[]
  for file in files do
    let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
    let obj ← IO.ofExcept ((← IO.ofExcept (j.getObjVal? "decls")).getObj?)
    for (name, _) in obj do
      names := names.push name
  if names.isEmpty then throw (IO.userError "Empty declaration index")
  for name in names.qsort (· < ·) do
    IO.println name
