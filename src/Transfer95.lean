import Final94
open MX19.Estimate.Spec
namespace MX95
/-- What the analytical argument actually reads from the old surface record. -/
structure Spectrum where
  spectral : Discrete39
end MX95
namespace CheckTransfer95
open Lean Elab Command
def replacements : NameMap Name := Id.run do
  let mut m : NameMap Name := {}
  m := m.insert ``Foundations43 ``MX95.Spectrum
  m := m.insert ``Foundations43.spectral ``MX95.Spectrum.spectral
  return m
def within (n : Name) : Bool :=
  n.toString.startsWith "MX" || n.toString.startsWith "_private." && n.toString.contains ".MX"

def substTerm (m : NameMap Name) (e : Expr) := e.replace fun t =>
  match t with
  | .const n l => if let some k := m.find? n then
      if n == k then none else some (.const k l)
    else none
  | _ => none

partial def copyProof (env : Environment) (m : NameMap Name) (n : Name) : CommandElabM (NameMap Name) := do
  if !within n || m.contains n then return m
  let some ci := env.find? n | throwError m!"missing declaration {n}"
  let mut out := m.insert n n
  let mut deps := ci.type.getUsedConstants
  if let some v := ci.value? true then deps := deps ++ v.getUsedConstants
  for d in deps do
    out ← copyProof env out d
  unless deps.any (fun d => out.getD d d != d) do return out
  let .thmInfo old := ci | throwError m!"non-theorem in changed path {n}"
  let key := `MX95.Transfer ++ n
  let ty := substTerm out old.type
  let val := substTerm out old.value
  logInfo m!"rechecking {key}"
  liftCoreM <| Lean.addDecl (.thmDecl {name := key, levelParams := old.levelParams, type := ty, value := val})
  return out.insert n key

set_option maxHeartbeats 750000000 in
set_option maxRecDepth 60000 in
run_cmd do
  let mut m := replacements
  for root in [``MX89.mx_zero] do
    m ← copyProof (← getEnv) m root
    unless m.getD root root != root do throwError m!"unchanged {root}"


end CheckTransfer95
#check MX95.Transfer.MX89.mx_zero
#print axioms MX95.Transfer.MX89.mx_zero
