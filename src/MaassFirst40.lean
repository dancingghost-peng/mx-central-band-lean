import Fourier40
import Decay40
import KShape40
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

theorem atHeight40 (F : Field31) (hy : 0 < y) :
    scaled31 F 1 y = mode40 (plane40 (pull33 F)) y := by
  simp only [scaled31,Nat.cast_one,Real.sqrt_one,Complex.ofReal_one,one_mul,
    div_one,mode40,val40 F _ hy]

theorem cuspDecay40 (p : Fall38 (pull33 F)) :
    Tendsto (mode40 (plane40 (pull33 F))) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := p
  have j : Tendsto (fun t : ℝ => C/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero_norm' _ j
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  change ‖∫ x in (0:ℝ)..1, tone31 1 x * plane40 (pull33 F) (pt40 x y)‖ ≤ C/y
  have b (x : ℝ) (_ : x ∈ uIoc (0:ℝ) 1) :
      ‖tone31 1 x * plane40 (pull33 F) (pt40 x y)‖ ≤ C/y := by
    rw [norm_mul,toneNorm40,one_mul,val40 F x hy]
    exact (le_div_iff₀ hy).mpr (h ⟨pt40 x y,hy⟩)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const b

theorem maassFirst40 (ν : ℝ) (k : ℕ) (bound : -(7/64)^2 ≤ ν)
    (e : Eigen37 (1/4+ν) (pull33 F)) (p : Period35 F) (u : Fall38 (pull33 F)) :
    ∃ z : ℂ, ∀ t, 0 < t → scaled31 F 1 t = z * shape31 false k ν t := by
  have c (y : ℝ) (hy : 0 < y) : Function.Periodic (fun x => plane40 (pull33 F) (pt40 x y)) 1 := by
    intro x
    simp only [val40 F _ hy]
    exact p y hy x
  obtain ⟨z,h⟩ := (e.modeEq40 c).compare (kEquation40 ν k) (cuspDecay40 u)
    (smallK40 ν k bound) (shape31_some (hol:=false) (k:=k) (ν:=ν) bound)
  exact ⟨z,fun t ht => (atHeight40 F ht).trans (h t ht)⟩

end Spec
end Estimate
end MX19
