import GreenPlane91
import Rigid91
import End91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

open MX48 MX53 MX89
set_option maxRecDepth 28000

/-- All three assertions concern smooth probes and local weak solutions. -/
structure Tests (n : ℕ) : Prop where
  parts : Parts n
  separates : ∀ x : H n, (∀ p : Probe n, ⟪p.value,x⟫ = 0) → x=0
  elliptic : ∀ (x : H n) (l : ℝ), Weak x l →
    ∃ f : ℍ → ℂ, (x : ℍ → ℂ) =ᵐ[area43 n] f ∧ Autom33 n false 0 f ∧ Continuous f ∧ Eigen37 l f

theorem tests (sf : Squarefree n) (a : Tests n) : Local n :=
  ⟨a.parts,a.separates,a.elliptic,liouville sf⟩

theorem real_green (sf : Squarefree n) (a : Tests n) :
    MX90.Green (ambient sf (tests sf a)) := green sf plane (tests sf a)

theorem match_JJ (sf : Squarefree n) (a : Tests n)
    {f : ℍ → ℂ} {M : ℝ} (c : Continuous f) (b : ∀ z, ‖f z‖ ≤ M)
    (aut : Autom33 n false 0 f) (x : H n)
    (e : (x : ℍ → ℂ) =ᵐ[area43 n] f) :
    output sf plane c b full = resolvent43 (J n) x :=
  full_eq sf plane (tests sf a) c b aut x e

theorem compact_j (sf : Squarefree n) (a : Tests n) (c : Charts sf) :
    IsCompactOperator (ambient sf (tests sf a)).j := cusp_compact sf (tests sf a) c

def make (sf : Squarefree n) (a : Tests n) (c : Charts sf) (e : Decay43 n) :
    MX90.SurfaceData sf := surface sf plane (tests sf a) c e

structure Remaining : Prop where
  tests : ∀ n, Squarefree n → Tests n
  charts : ∀ n, ∀ sf : Squarefree n, Nonempty (Charts sf)
  decay : ∀ n, Squarefree n → Decay43 n
  gap : Kim43

theorem data (d : Remaining) : Data :=
  ⟨plane,fun n sf => tests sf (d.tests n sf),d.charts,d.decay,d.gap⟩

theorem foundations_of (d : Remaining) : Foundations43 := foundations (data d)

open MX90
theorem mx_zero (d : Remaining) (D : DeligneStatement) (K : Satake) (R : Articles)
    (ls : Large) (w : Walfisz) (abl : MX83.Positive83) (bt : IntervalBT)
    (pv : PV) (hb : HB)
    {base b radius : ℝ} (hs : 0 < base) (hd : 0 < radius) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ radius → φ y = 1/2)
    (X : ℕ → ℕ) (shell : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (bounded : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (MX.coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  exact MX90.audited (b:=b) (surfaces (data d)) D K R ls w abl bt pv hb hs hd φ flat X shell mask bad bounded
end MX91
