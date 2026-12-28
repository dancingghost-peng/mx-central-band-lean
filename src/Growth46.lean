import Walls46
import Convex46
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
variable [Fact q.Prime] {χ : Char45 q} {D : Bad46} {G : ℂ → ℂ}
    {δ : Fin m → ℂ} {ψ : AddChar (ZMod q) ℂ}

theorem Equation46.strip (E : Equation46 a D G δ ψ χ) (r : archReg46 G)
    (u : absolute44 a) : Analytic46 E.L (-1) 2 := by
  apply convex46 E.holo E.finiteOrder
  obtain ⟨j,B,v,b⟩ := (r (-1) (-1) le_rfl (by norm_num)).growth
  let C := ‖∏ j, δ j‖ * (q:ℝ)^m * ‖gaussSum χ ψ ^ m‖
  have y : 0 ≤ fixedCost46 D :=
    tsum_nonneg (fun i => mul_nonneg (norm_nonneg _) (D.pos i).le)
  have z : 0 ≤ globalCost46 a :=
    tsum_nonneg (fun i => div_nonneg (norm_nonneg _) (by positivity))
  have g : 0 ≤ C := by unfold C; positivity
  refine ⟨j,B * fixedCost46 D * C * globalCost46 a + globalCost46 a + 1,by positivity,?_⟩
  intro s e
  rcases e with l|h
  · have t : s ∈ region46 (-1) (-1) := ⟨l.ge,l.le⟩
    rw [E.fe _ (by linarith),norm_mul,norm_mul,norm_mul,qWall46 _ _ _ l]
    have g₁ := mul_le_mul (b s t) (localWall46 D χ l) (norm_nonneg _) (by positivity)
    refine (mul_le_mul (mul_le_mul_of_nonneg_right g₁ g) (dualWall46 u χ l)
      (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ = B * fixedCost46 D * C * globalCost46 a * (1+|s.im|)^j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [E.dirichlet _ (by linarith)]
  refine (rightWall46 u χ h).trans ?_
  have q1 : 1 ≤ (1+|s.im|)^j := one_le_pow₀ (by simp)
  have q2 : 0 ≤ B * fixedCost46 D * C * globalCost46 a := by positivity
  exact (le_add_of_nonneg_left q2).trans (by
    exact le_trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
      (le_mul_of_one_le_right (by positivity) q1))

end Spec
end Estimate
end MX19
