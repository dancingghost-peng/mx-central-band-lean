import Limit85
import End47
noncomputable section
open MX19.Estimate.Spec
namespace MX86
open MX19.Estimate
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Classical

/-- Named local eigenvalue inequalities. Both refer to the actual Source41,
    in the project's unitary Hecke normalization. No auxiliary L-functions. -/
structure RootInput : Prop where
  deligne : ∀ {n k p : ℕ} {ν : ℝ} {F : Field31} {L : ℕ → ℝ}, Squarefree n →
    Source41 n true k ν F L → p.Prime → ¬ p ∣ n → |L p| ≤ 2
  kimSarnak : ∀ {n k p : ℕ} {ν : ℝ} {F : Field31} {L : ℕ → ℝ}, Squarefree n →
    Source41 n false k ν F L → p.Prime → ¬ p ∣ n →
    |L p| ≤ (p:ℝ)^((7:ℝ)/64) + ((p:ℝ)^((7:ℝ)/64))⁻¹

theorem rootGood {n : ℕ} {V : Resolution34 U39} (A : Blocks37 V) (C : RootInput)
    (sf : Squarefree n) (h : Bool) (i : ℕ) :
    Piece34.Good36 ((A.modes reg38).ops regular38 reg38 sf h i) := by
  apply (Piece34.goodIff41 _).mpr
  intro j p hp v
  have aux : ∀ {h₀ : Bool} {k₀ : ℕ} {ν : ℝ} {F : Field31} {L : ℕ → ℝ}, Source41 n h₀ k₀ ν F L →
      |L p| ≤ (p:ℝ)^theta31 h₀ + ((p:ℝ)^theta31 h₀)⁻¹ := by
    intro h₀ k₀ ν F L hs
    cases h₀
    · exact C.kimSarnak sf hs hp v
    · simpa [theta31,one_add_one_eq_two] using C.deligne sf hs hp v
  have e := aux (A.source41 sf h i j)
  rw [Piece34.tab36,dif_pos hp] at e
  exact e

end MX86
end

/- Recheck the three places where the old route constructs Classical41,
   and their downstream proofs. The two fully applied adapters only supplied
   that object. Their type and their output are now RootInput. -/
namespace RootLift86
open MX19.Estimate.Spec
open Lean Elab Command

def replacements : NameMap Name := Id.run do
  let mut m : NameMap Name := {}
  for (x,y) in [(``Arithmetic47,``MX86.RootInput),(``Arithmetic44,``MX86.RootInput),
      (``Classical41,``MX86.RootInput),(``Blocks37.good41,``MX86.rootGood),
      (``Arithmetic47.previous,``MX86.RootInput),(``Arithmetic44.classical41,``MX86.RootInput)] do
    m := m.insert x y
  return m

def within (n : Name) : Bool :=
  n.toString.startsWith "MX" || n.toString.startsWith "_private." && n.toString.contains ".MX"

def substTerm (m : NameMap Name) (e : Expr) := e.replace fun t =>
  if t.isAppOfArity ``Arithmetic44.classical41 2 then
    let a := t.getAppArgs[0]!
    if a.isAppOfArity ``Arithmetic47.previous 2 then some a.getAppArgs[0]! else some a
  else if t.isAppOfArity ``Arithmetic47.previous 2 then some t.getAppArgs[0]!
  else match t with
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
  let key := `MX86.Direct ++ n
  let ty := substTerm out old.type
  let val := substTerm out old.value
  logInfo m!"rechecking {key}"
  liftCoreM <| Lean.addDecl (.thmDecl {name := key, levelParams := old.levelParams, type := ty, value := val})
  return out.insert n key

set_option maxHeartbeats 750000000 in
set_option maxRecDepth 60000 in
run_cmd do
  let mut m := replacements
  for root in [``common_eight47,``MX85.row7_zero,``MX85.exit85,``MX85.excess85] do
    m ← copyProof (← getEnv) m root
    unless m.getD root root != root do throwError m!"unchanged {root}"

end RootLift86
#check MX86.Direct.MX85.exit85
#print axioms MX86.Direct.MX85.exit85
