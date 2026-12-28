import Band46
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
/-- A finite order bound, restricted to the one closed strip used here.
No order or constant is required to be uniform in the twist. -/
def order46 (L : ℂ → ℂ) : Prop :=
  ∃ (j : ℕ) (C : ℝ), 0 < C ∧ ∀ z ∈ region46 (-1) 2,
    ‖L z‖ ≤ C * Real.exp (C * (1+‖z‖)^j)

theorem powerExp46 (z : ℂ) (h : z ∈ region46 (-1) 2) (j : ℕ) :
    (1+‖z‖)^j ≤ (Real.exp 3 * (j.factorial:ℝ)) * Real.exp |z.im| := by
  have t : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith [h.1],h.2⟩
  have v : 1+‖z‖ ≤ 3+|z.im| := by linarith [Complex.norm_le_abs_re_add_abs_im z]
  have w := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ 3+|z.im|) j
  rw [div_le_iff₀ (by positivity),Real.exp_add] at w
  exact (pow_le_pow_left₀ (by positivity) v j).trans (w.trans_eq (by ring))

end Spec
end Estimate
end MX19
