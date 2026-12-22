import Lean

/-! Inspect the dependencies of compiled project declarations, including private
theorems. Walk types and bodies in the imported kernel environment directly.
The proof modules do not import this inspection tool. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let some roots := args.head? | throw (IO.userError "missing root modules")
  let imports : Array Import := ((roots.splitOn ",").map fun s => { module := s.toName }).toArray
  let env ← importModules imports {}
  let checked := env.checked.get
  let selected := (args.drop 1).toArray
  let mut stack : Array Name := #[]
  let mut localCount := 0
  for mod in env.header.modules, data in env.header.moduleData do
    let key := mod.module.toString
    if selected.contains key || (selected.contains "+grid" &&
        (key.startsWith "GridPiece" || key.startsWith "GridBatch")) then
      let mut theorems := 0
      for n in data.constNames do
        let some c := checked.find? n | throw (IO.userError s!"missing local declaration {n}")
        if let .axiomInfo _ := c then
          throw (IO.userError s!"local axiom {n} in {key}")
        if let .thmInfo _ := c then
          theorems := theorems + 1
        stack := stack.push n
      localCount := localCount + data.constNames.size
      IO.println s!"MODULE {key} {data.constNames.size} {theorems}"
  if localCount == 0 then throw (IO.userError "no project declarations found")
  let mut seen : NameSet := {}
  let mut axs : NameSet := {}
  while let some n := stack.back? do
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := checked.find? n | throw (IO.userError s!"missing dependency {n}")
    if let .axiomInfo _ := c then
      unless [`propext, `Quot.sound, `Classical.choice].contains n do
        throw (IO.userError s!"unexpected axiom {n}")
      axs := axs.insert n
    for parent in c.getUsedConstantsAsSet do
      if !seen.contains parent then stack := stack.push parent
  for n in axs.toArray.qsort Name.lt do
    IO.println s!"USED {n}"
  IO.println s!"CLOSURE {localCount} {seen.size}"
