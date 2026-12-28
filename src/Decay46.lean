import Rapid46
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
open DirichletCharacter
open scoped Real
variable {q m N b : ℕ} {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
variable {U : Set ℂ}
def growth46 (U : Set ℂ) (L : ℂ → ℂ) :=
  ∃ (j : ℕ) (D : ℝ), 0 < D ∧ ∀ s ∈ U, ‖L s‖ ≤ D*(1+|s.im|)^j

theorem decrease46 (W : Window46 w) {L : ℂ → ℂ} (h : growth46 U L)
    {r : ℝ} (hr : 0 ≤ r) (hs : ∀ s ∈ U, |s.re| ≤ r) :
    ∃ D : ℝ, 0 < D ∧ ∀ s ∈ U,
    ‖mellin (g46 w) s * L s‖ ≤ D * (1+s.im^2)⁻¹ := by
  obtain ⟨j,A,a,u⟩ := h
  obtain ⟨B,v,d⟩ := mellinRapid46 hr W (j+2)
  refine ⟨A*B,by positivity,fun s e => ?_⟩
  rw [norm_mul,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖mellin (g46 w) s‖ * (A*(1+|s.im|)^j) * (1+|s.im|)^2 := by
      gcongr
      · exact u s e
      · nlinarith [sq_abs s.im,abs_nonneg s.im]
    _ = A*((1+|s.im|)^(j+2)*‖mellin (g46 w) s‖) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (d s (hs s e)) a.le

theorem vertical46 (W : Window46 w) (σ : ℝ) :
    Complex.VerticalIntegrable (mellin (g46 w)) σ := by
  have g : growth46 {s : ℂ | |s.re| ≤ |σ|} (fun _ => 1) := by
    refine ⟨0,1,one_pos,?_⟩; simp
  obtain ⟨D,_,h⟩ := decrease46 W g (abs_nonneg σ) (fun _ e => e)
  have u : Continuous (mellin (g46 w)) :=
    (show Differentiable ℂ (mellin (g46 w)) from fun s => (W.mellin s).2).continuous
  refine (integrable_inv_one_add_sq.const_mul D).mono' (by fun_prop) ?_
  filter_upwards with t
  simpa using h (σ+t*Complex.I) (by simp)

end Spec
end Estimate
end MX19
