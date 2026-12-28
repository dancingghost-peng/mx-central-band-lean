import Shawl82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

open scoped Topology ContDiff

theorem bump_jet (k : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∀ x, |iteratedDeriv k bump x| ≤ C := by
  have h : ContDiff ℝ k bump := bump_diff.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨L,hl⟩ := (isCompact_Icc (a:=(11/10:ℝ)) (b:=19/10)).exists_bound_of_continuousOn
    (h.continuous_iteratedDeriv' k).continuousOn
  refine ⟨max 1 L,le_max_left ..,fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (11/10:ℝ) (19/10)
  · rw [←Real.norm_eq_abs]
    exact (hl x hx).trans (le_max_right ..)
  have he : bump =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport (fun h' => hy (bump_supp h'))
  rw [same_deriv he k,iteratedDeriv_const]
  simp

theorem scale_jet (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : ℝ), 0 < A → ∀ x : ℝ,
      |iteratedDeriv k (fun t : ℝ => bump (t/A)) x| ≤ A⁻¹^k*C := by
  obtain ⟨C,hC,h⟩ := bump_jet k
  refine ⟨C,hC,fun A hA x => ?_⟩
  have hf : ContDiff ℝ k bump := bump_diff.of_le (WithTop.coe_le_coe.mpr le_top)
  simp_rw [div_eq_inv_mul]
  rw [iteratedDeriv_comp_const_mul hf,abs_mul,abs_of_nonneg (by positivity : 0 ≤ A⁻¹^k)]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

end MX82

