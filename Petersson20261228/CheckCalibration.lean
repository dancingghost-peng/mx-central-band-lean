import Lean
import Lean.Replay

open Lean

/- Replay only the new module against the already compiled imports. -/
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let external : Array Name := #[`DirectGap, `Lines96]
  let localNames : Array Name := #[`ColumnCalibration]
  let imports := external.map fun n => ({ module := n } : Import)
  let mut env ← importModules imports {} 0
  let mut count := 0
  let mut i := 0
  for n in localNames do
    let path ← findOLean n
    let parts ← readModuleDataParts #[path]
    if parts.size != 1 then throw <| IO.userError s!"Unexpected file layout: {n}"
    if h : parts.size = 0 then throw <| IO.userError "empty olean" else
    let (mod, _) := parts[0]
    let mut constants := {}
    for name in mod.constNames, ci in mod.constants do
      constants := constants.insert name ci
    env ← env.replay constants
    for ci in mod.constants do
      if !ci.isUnsafe && !ci.isPartial then
        unless (env.toKernelEnv.find? ci.name).isSome do
          throw <| IO.userError s!"Missing safe kernel constant {ci.name} in {n}"
    count := count + mod.constants.size
    i := i+1
    if i % 50 == 0 || i == localNames.size then
      IO.println s!"{i} modules read through {n}, {count} constant records"
      (← IO.getStdout).flush
  for name in [`MXPaper.petersson_row, `MXPaper.petersson_block, `MXPaper.physical_block,
      `MXPaper.mass_eq, `MXPaper.sieve_iff, `MXPaper.mx_zero_calibrated] do
    unless (env.toKernelEnv.find? name).isSome do
      throw <| IO.userError s!"Missing theorem {name}"
  IO.println "Column calibration kernel replay completed."
