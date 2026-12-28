import Lean
import Lean.Replay

open Lean

/- Read the closure in topological order. Recheck project declarations against
   a single environment formed solely from the non-project imports. This
   supplements, and does not replace, elaboration from source. -/
def moduleList (path : String) : IO (Array Name) := do
  let names := (← IO.FS.lines path).map (fun s => s.trimAscii.toString.toName)
  return names.filter (· != Name.anonymous)

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let external ← moduleList "scripts/external.txt"
  let localNames ← moduleList "scripts/modules.txt"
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
  for name in [`MX96.mx_zero, `MXRelease.mx_zero] do
    unless (env.toKernelEnv.find? name).isSome do
      throw <| IO.userError s!"Missing theorem {name}"
  IO.println "Project kernel replay completed."
