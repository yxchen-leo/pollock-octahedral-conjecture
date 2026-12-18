import Lean

/- Read two compiled environments without merging declarations. Compare the
   expressions defining the requested propositions to theorems' types.
   The separate fresh replay and axiom checks cover the proof bodies. -/
open Lean

def declaredType (env : Environment) (n : Name) : IO (List Name × Expr) := do
  let some (.thmInfo info) := env.find? n
    | throw (IO.userError s!"missing theorem {n}")
  return (info.levelParams, info.type)

def specification (env : Environment) (n : Name) : IO (List Name × Expr) := do
  let some (.defnInfo info) := env.find? n
    | throw (IO.userError s!"missing specification {n}")
  unless info.type == mkSort Level.zero do
    throw (IO.userError s!"specification must define a proposition: {n}")
  return (info.levelParams, info.value)

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw (IO.userError "give the names of theorems to compare")
  let spec ← importModules #[{ module := `Challenge }] {}
  let sol ← importModules #[{ module := `Solution }] {}
  if sol.header.moduleNames.contains `Challenge || spec.header.moduleNames.contains `Solution then
    throw (IO.userError "interface module leakage")
  for a in args do
    let n := a.toName
    let t ← specification spec n
    let u ← declaredType sol n
    unless t == u do
      throw (IO.userError s!"different compiled types for {n}")
    IO.println s!"MATCH {n}"
