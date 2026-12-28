import End39
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}
open scoped NNReal
variable {l t a b x y : ℝ} {u v w : ℝ → ℂ}

theorem toneD40 (x : ℝ) :
    HasDerivAt (tone31 1) ((-(2*π*Complex.I))*tone31 1 x) x := by
  have d := (((hasDerivAt_id' x).ofReal_comp.neg).mul_const (2*π*Complex.I)).cexp
  unfold tone31
  simpa [mul_comm] using d

theorem toneC40 : Continuous (tone31 1) :=
  continuous_iff_continuousAt.mpr (fun x => (toneD40 x).continuousAt)

theorem toneNorm40 (x : ℝ) : ‖tone31 1 x‖ = 1 := by
  rw [tone31,Complex.norm_exp]
  simp

theorem part40 (p : Function.Periodic u 1) (d : ∀ x, HasDerivAt u (v x) x)
    (c : Continuous v) :
    four31 v 1 = (2*π*Complex.I) * four31 u 1 := by
  have b : Continuous u := continuous_iff_continuousAt.mpr (fun x => (d x).continuousAt)
  have a := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=0) (b:=1) toneC40.continuousOn b.continuousOn (fun x _ => toneD40 x)
    (fun x _ => d x) ((continuous_const.mul toneC40).intervalIntegrable 0 1)
    (c.intervalIntegrable 0 1)
  have e := period31 p 1 0
  simp only [zero_add] at e
  unfold four31
  rw [a,e,sub_self]
  simp_rw [mul_assoc,intervalIntegral.integral_const_mul]
  ring

theorem partTwice40 (p : Function.Periodic u 1) (d : ∀ x, HasDerivAt u (v x) x)
    (dd : ∀ x, HasDerivAt v (w x) x) (c : Continuous w) :
    four31 w 1 = -((2*π:ℂ)^2)*four31 u 1 := by
  have b : Continuous v := continuous_iff_continuousAt.mpr (fun x => (dd x).continuousAt)
  have pv : Function.Periodic v 1 := by
    intro x
    have e := (d (x+1)).scomp (h:=fun s => s+1) x ((hasDerivAt_id' x).add_const 1)
    simp only [Function.comp_def,p _,one_smul] at e
    exact e.unique (d x)
  rw [part40 pv dd c,part40 p d b,← mul_assoc,← sq,mul_pow,Complex.I_sq]
  ring

end Spec
end Estimate
end MX19
