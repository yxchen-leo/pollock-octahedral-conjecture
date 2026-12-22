import Lean

/- Check the proof graph of the compiled solution by reading theorem bodies.
   No proof module imports this diagnostic. -/
open Lean
set_option autoImplicit false

private def body (env : Environment) (n : Name) : IO TheoremVal := do
  let some (.thmInfo t) := env.checked.get.find? n
    | throw (IO.userError s!"missing theorem {n}")
  return t

private def needs (env : Environment) (n kind : Name) (expected : Array Name) : IO Unit := do
  let t ← body env n
  unless t.type.getAppFn.isConstOf kind do
    throw (IO.userError s!"unexpected head for {n}")
  let used := t.value.getUsedConstants
  for child in expected do
    unless used.contains child do
      throw (IO.userError s!"no direct reference from {n} to {child}")

private def gridName (tag : String) (i : Nat) : Name :=
  Name.str `Octahedral.Grid (tag ++ toString i)

private def gridRange (tag : String) (offset size : Nat) : Array Name :=
  (Array.range size).map fun j => gridName tag (offset+j)

private def proofRefs (env : Environment) (root stop : Name) : IO NameSet := do
  let mut stack : Array Name := #[root]
  let mut seen : NameSet := {}
  let checked := env.checked.get
  while let some n := stack.back? do
    stack := stack.pop
    if seen.contains n then continue
    let some (.thmInfo t) := checked.find? n | continue
    seen := seen.insert n
    if n == stop then continue
    for next in t.value.getUsedConstants do
      if !seen.contains next then stack := stack.push next
  return seen

private def proofChain (env : Environment) (root : Name) (via : Array Name) : IO Unit := do
  let used ← proofRefs env root `Octahedral.Grid.all_tiles
  for n in via do
    unless used.contains n do throw (IO.userError s!"no proof path from {root} to {n}")
    IO.println s!"PATH {root} {n}"

private def partProofs (env : Environment) (i : Nat) : IO Nat := do
  let n := gridName "tile" i
  let t ← body env n
  unless t.type.getAppFn.isConstOf `Octahedral.Grid.Tile do
    throw (IO.userError s!"unexpected tile type for {n}")
  let mut checkedParts : Array Name := #[]
  for child in t.value.getUsedConstants do
    let some (.thmInfo p) := env.checked.get.find? child | continue
    if p.type.getAppFn.isConstOf `Octahedral.Grid.Checked then
      checkedParts := checkedParts.push child
  unless checkedParts.size > 0 do throw (IO.userError s!"empty tile {i}")
  for j in [:checkedParts.size] do
    let tag := s!"okpart{i}_{j}"
    unless checkedParts.any (fun x => x.getString! == tag) do
      throw (IO.userError s!"missing slice {tag}")
  return checkedParts.size

private def batchProofs (env : Environment) (i : Nat) : IO Nat := do
  let mut count := 0
  let mut pieces := ""
  needs env (gridName "batch" i) `Octahedral.Grid.Tiles (gridRange "piece" (i*16) 16)
  for j in [i*16:i*16+16] do
    needs env (gridName "piece" j) `Octahedral.Grid.Tiles (gridRange "tile" (j*8) 8)
    let mut slices := 0
    for k in [j*8:j*8+8] do
      slices := slices + (← partProofs env k)
    count := count + slices
    pieces := pieces ++ s!" {slices}"
  IO.println s!"BATCH {i}{pieces}"
  return count

def main (_ : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Complete}] {}
  proofChain env `Octahedral.Complete.manuscript_main
    #[`Octahedral.Complete.pollock, `Octahedral.Complete.pollock_positive,
      `Octahedral.Complete.optimal_count, `Octahedral.Complete.optimal_threshold]
  let inputs := #[`Octahedral.Bands.all_five, `Octahedral.Mordell.jonesPall,
    `Octahedral.Complete.cover, `Octahedral.Paper.vector_cover, `Octahedral.Grid.all_tiles]
  proofChain env `Octahedral.Complete.pollock inputs
  proofChain env `Octahedral.Complete.pollock_positive inputs
  proofChain env `Octahedral.Mordell.jonesPall
    #[`Octahedral.Split.via_1_6_16, `Octahedral.Split.via_1_40_120,
      `Octahedral.Split.via_1_1_24, `Octahedral.Split.via_5_8_40,
      `Octahedral.Split.row_1_1_16, `Octahedral.Split.from113_1_3_36,
      `Octahedral.Split.row_1_4_36, `Octahedral.Split.row_1_24_72,
      `Octahedral.Split.row_8_9_24, `Octahedral.Split.from336_1_48_144,
      `Octahedral.Split.row_1_2_32, `Octahedral.Split.via_1_5_40,
      `Octahedral.Split.row_1_5_25, `Octahedral.Split.row_1_8_64]
  proofChain env `Octahedral.Seven.tableI_regular
    #[`Octahedral.Seven.regular_1_1_21, `Octahedral.Seven.regular_1_9_21,
      `Octahedral.Seven.regular_1_12_36, `Octahedral.Seven.regular_1_21_21,
      `Octahedral.Seven.regular_3_3_7, `Octahedral.Seven.regular_3_7_7,
      `Octahedral.Seven.regular_3_7_63]
  needs env `Octahedral.Grid.all_tiles `Octahedral.Grid.Tiles (gridRange "batch" 0 118)
  let mut total := 0
  for i in [:118] do
    total := total + (← batchProofs env i)
  IO.println s!"GRID 118 1888 15104 {total}"
