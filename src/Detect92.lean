import Lift92
import Smooth92
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX92
open MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

open scoped Manifold
open UpperHalfPlane

theorem detect {a : ℍ → ℝ} (i : LocallyIntegrable a volume)
    (p : ∀ f, Sm f → HasCompactSupport (onH37 f) → (∫ z : ℍ, f z * a z) = 0) :
    ∀ᵐ z, a z = 0 := by
  letI : IsManifold 𝓘(ℝ,ℂ) ∞ ℍ := isOpenEmbedding_coe.isManifold_singleton
  apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ,ℂ) i
  intro g h t
  have j : Sm (wrap g) := by
    intro x hx
    let z : ℍ := ⟨x,hx⟩
    have u : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ ofComplex x := by
      rw [_root_.contMDiffAt_iff]
      constructor
      · exact (contMDiffAt_ofComplex (n:=∞) hx).continuousAt
      · simpa using! (contDiffAt_id (𝕜:=ℝ) (n:=∞)).congr_of_eventuallyEq
          (eventuallyEq_coe_comp_ofComplex (show 0<x.im from hx))
    have v := contMDiffAt_iff_contDiffAt.mp ((h _).comp x u)
    refine v.congr_of_eventuallyEq ?_
    filter_upwards [hnhds hx] with y hy
    simp [wrap,Function.comp_def,ofComplex_apply_of_im_pos (show 0 < y.im from hy),show 0<y.im from hy]
  have j' := p _ j (by rw [wrap_fn];exact t)
  simpa only [wrap_val,smul_eq_mul] using j'
end MX92
