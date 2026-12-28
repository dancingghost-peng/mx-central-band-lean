import Equation46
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
variable [hpq : Fact q.Prime]
def fixedCost46 (D : Bad46) := ∑' i, ‖D.expand.c i‖ * D.expand.s i

theorem localWall46 (D : Bad46) (χ : Char45 q) {s : ℂ} (e : s.re = -1) :
    ‖D.value χ s‖ ≤ fixedCost46 D := by
  have h : s.re < 0 := by linarith
  rw [D.evaluate χ h,localSum46]
  refine (norm_tsum_le_tsum_norm (localAbs46 D.fixed D.pos χ h)).trans ?_
  have a : Summable (fun i => ‖D.expand.c i‖ * D.expand.s i) := by
    simpa using D.fixed.moment one_pos
  refine (localAbs46 D.fixed D.pos χ h).tsum_le_tsum ?_ a
  intro i
  rw [localTerm46,norm_mul,norm_mul,monReal46 (D.pos i),Complex.neg_re,e,neg_neg,Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _))
    (D.pos i).le

def globalCost46 (a : ℕ → ℂ) := ∑' b : ℕ, ‖a b‖ / (b:ℝ)^(2:ℝ)
theorem rightWall46 (u : absolute44 a) (χ : Char45 q) {s : ℂ} (e : s.re = 2) :
    ‖series46 a χ s‖ ≤ globalCost46 a := by
  have g : 1 < s.re := by linarith
  have t := Labs46 u χ g
  refine (norm_tsum_le_tsum_norm t).trans (t.tsum_le_tsum ?_ (u _ (by norm_num)))
  intro i
  simpa only [e] using LtermBound46 χ g a i

theorem dualWall46 (u : absolute44 a) (χ : Char45 q) {s : ℂ} (e : s.re = -1) :
    ‖dual46 a χ s‖ ≤ globalCost46 a := by
  have v : absolute44 (fun i => star (a i)) := by simpa [absolute44] using u
  simpa [dual46,globalCost46] using rightWall46 v χ⁻¹ (s:=1-s) (by simp [e];norm_num)

theorem qWall46 (δ : Fin m → ℂ) (ψ : AddChar (ZMod q) ℂ) (χ : Char45 q)
    {s : ℂ} (e : s.re = -1) :
    ‖atQ46 δ ψ χ s‖ = ‖∏ j, δ j‖ * (q:ℝ)^m * ‖gaussSum χ ψ ^ m‖ := by
  have v := hpq.out.pos
  rw [ramified46,norm_mul,norm_mul,monReal46 (by positivity),Complex.neg_re,e,
    neg_neg,Real.rpow_one]

end Spec
end Estimate
end MX19
