module

import Lean.Data.Json

/-!
Check coverage of the declaration index by an export. Input on stdin
contains the name and declaration records of Lean's NDJSON format.
The independent proof checkers consume the entire unmodified export.
-/

open Lean

private def getName (names : Array String) (i : Nat) : IO String := do
  let some name := names[i]? | throw (IO.userError s!"Unknown name index {i}")
  return name

private def declarationName (names : Array String) (j : Json) : IO String := do
  getName names (← IO.ofExcept (j.getObjValAs? Nat "name"))

private def readExport : IO (Std.TreeSet String × Std.TreeSet String) := do
  let input ← IO.getStdin
  let mut names := #[""]
  let mut decls : Std.TreeSet String := ∅
  let mut axioms : Std.TreeSet String := ∅
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let j ← IO.ofExcept (Json.parse line)
    if let .ok idx := j.getObjValAs? Nat "in" then
      unless idx == names.size do throw (IO.userError "Gap in exported names")
      let num := j.getObjValD "num"
      let entry := if num.isNull then j.getObjValD "str" else num
      let parent ← getName names (← IO.ofExcept (entry.getObjValAs? Nat "pre"))
      let label ← if num.isNull then IO.ofExcept (entry.getObjValAs? String "str")
        else do pure (toString (← IO.ofExcept (entry.getObjValAs? Nat "i")))
      names := names.push (if parent.isEmpty then label else parent ++ "." ++ label)
    else if let .ok group := j.getObjVal? "inductive" then
      for key in ["types","ctors","recs"] do
        for item in (← IO.ofExcept ((group.getObjValD key).getArr?)) do
          decls := decls.insert (← declarationName names item)
    else
      for key in ["def","thm","opaque","quot","axiom"] do
        if let .ok item := j.getObjVal? key then
          let name ← declarationName names item
          decls := decls.insert name
          if key == "axiom" then axioms := axioms.insert name
  return (decls,axioms)

public def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Expected the declaration index")
  let expected := (← IO.FS.readFile file).lines.map (·.toString) |>.toList
  if expected.isEmpty then throw (IO.userError "Empty declaration index")
  let (decls,axioms) ← readExport
  for name in expected do
    unless decls.contains name do throw (IO.userError s!"Missing declaration {name}")
  for name in axioms do
    unless ["propext","Quot.sound","Classical.choice"].contains name do
      throw (IO.userError s!"Unexpected axiom {name}")
  IO.println s!"Indexed declarations present in the export: {expected.length}/{expected.length}"
  IO.println s!"Declarations including dependencies: {decls.size}"
  IO.println s!"Axioms in export: {axioms.toList}"
