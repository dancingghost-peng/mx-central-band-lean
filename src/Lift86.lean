import Paper83
open Finset Filter
noncomputable section
namespace MX86
open MX MX79 Real
open MX76 (environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-- The same geometry as Chart, without the equality to a four-factor maximum. -/
structure Slice (H X t M N b : ℕ) (Q : Finset ℕ) (f : ℕ → ℝ) : Prop where
  pos : 0<N
  lo : MX77.y0 H < N
  endpts : N ≤ b ∧ b ≤ 2*N ∧ (b:ℝ) ≤ MX48.cut H
  hw : MX78.CoeffWindow H X t f (PrimeBand N b)
  has : (PrimeBand N b).Nonempty
  top : Live t M f
  window : Window H X (pad M) N (PrimeBand N b) Q
  scale : (H:ℝ)/(2*logScale H^20) < (M:ℝ)*N ∧ M*N ≤ H/2

/-- A lossless encoding of a possible square failure. The threshold is chosen
    so that the existing implications can be rechecked without changing arithmetic. -/
def breach (H X t : ℕ) (Q : Finset ℕ) : Prop :=
  ∃ M N b f, Slice H X t M N b Q f ∧
    (H:ℝ)*N/logScale H^(310:ℝ) < signed H X t M N b Q f

def signal (H X t : ℕ) (Q : Finset ℕ) :=
  2 * (H/logScale H^(9/4:ℝ)) + if breach H X t Q then (1:ℝ) else 0

theorem start (B : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
    2 * (H/logScale H^(9/4:ℝ)) < signal H X t Q →
    ∃ M N b f, Slice H X t M N b Q f ∧
      (H:ℝ)*N/logScale H^(310:ℝ) < signed H X t M N b Q f := by
  refine Eventually.of_forall fun H X t Q _ _ _ _ h => ?_
  by_contra hn
  have hb : ¬breach H X t Q := hn
  simp [signal,hb] at h

end MX86
end
/- Reuse only rechecked proof terms. No theorem or declaration is modified in place.
   Map the eight common projections, the tested statistic and the initial implication.
   Only theorem nodes that change are emitted, each as a kernel-checked thmDecl.
   An attempt to read the discarded value projection is a hard failure. -/
namespace Lift86
open Lean Elab Command

def replacements : NameMap Name := Id.run do
  let mut m : NameMap Name := {}
  for (x,y) in [(``MX79.Chart, ``MX86.Slice),(``MX79.Chart.pos, ``MX86.Slice.pos),
      (``MX79.Chart.lo, ``MX86.Slice.lo),(``MX79.Chart.endpts, ``MX86.Slice.endpts),
      (``MX79.Chart.hw, ``MX86.Slice.hw),(``MX79.Chart.has, ``MX86.Slice.has),
      (``MX79.Chart.top, ``MX86.Slice.top),(``MX79.Chart.window, ``MX86.Slice.window),
      (``MX79.Chart.scale, ``MX86.Slice.scale),(``MX79.drift, ``MX86.signal),
      (``MX79.obstruction, ``MX86.start)] do
    m := m.insert x y
  return m

def within (n : Name) : Bool :=
  ["MX79.","MX80.","MX81.","MX82.","MX83."].any fun s => n.toString.contains s

def substTerm (m : NameMap Name) (e : Expr) := e.replace fun t =>
  match t with
  | .const n l => if let some k := m.find? n then
      if n == k then none else some (.const k l)
    else none
  | _ => none

partial def copyProof (env : Environment) (m : NameMap Name) (n : Name) : CommandElabM (NameMap Name) := do
  if !within n || m.contains n then return m
  if n == ``MX79.Chart.value then throwError "the discarded equality is used"
  let some ci := env.find? n | throwError m!"missing declaration {n}"
  let mut out := m.insert n n
  let mut deps := ci.type.getUsedConstants
  if let some v := ci.value? true then deps := deps ++ v.getUsedConstants
  for d in deps do
    out ← copyProof env out d
  unless deps.any (fun d => out.getD d d != d) do return out
  let .thmInfo old := ci | throwError m!"non-theorem in changed path {n}"
  let key := `MX86.Transport ++ n
  let ty := substTerm out old.type
  let val := substTerm out old.value
  logInfo m!"rechecking {key}"
  liftCoreM <| Lean.addDecl (.thmDecl {name := key, levelParams := old.levelParams, type := ty, value := val})
  return out.insert n key

set_option maxHeartbeats 600000000 in
set_option maxRecDepth 40000 in
run_cmd do
  let m ← copyProof (← getEnv) replacements ``MX83.direct83
  unless m.find? ``MX83.direct83 == some `MX86.Transport.MX83.direct83 do
    throwError "did not reach the modified output"
end Lift86

#check MX86.Transport.MX83.direct83
#print axioms MX86.Transport.MX83.direct83
