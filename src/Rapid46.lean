import Lap46
import Window46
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
open MX18
variable {L : ℝ}
theorem lapBase46 (hL : 0 ≤ L) (p : Test) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re| ≤ L → ‖lap46 p s‖ ≤ C := by
  obtain ⟨R,hR,hp⟩ := p.cp.exists_pos_le_norm
  refine ⟨Real.exp (L*R)*(∫ u, ‖p.f u‖)+1,by
    have e : 0 ≤ ∫ u, ‖p.f u‖ := integral_nonneg (fun u => norm_nonneg (p.f u))
    positivity,?_⟩
  intro s hs
  have c : Continuous (expo46 s) := by unfold expo46; fun_prop
  have z : Integrable (fun u => expo46 s u * p.f u) :=
    (c.mul p.sm.continuous).integrable_of_hasCompactSupport p.cp.mul_left
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine le_trans (integral_mono z.norm (p.int.norm.const_mul (Real.exp (L*R))) ?_) (by linarith)
  intro x
  simp only [norm_mul]
  by_cases h : R ≤ ‖x‖
  · simp [hp x h]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [expo46,Complex.norm_exp,Real.exp_le_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_neg]
  exact mul_le_mul hs (by simpa [Real.norm_eq_abs] using (le_of_not_ge h)) (abs_nonneg _) hL

theorem lapRapid46 (hL : 0 ≤ L) (j : ℕ) (p : Test) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re| ≤ L → (1+|s.im|)^j * ‖lap46 p s‖ ≤ C := by
  induction j generalizing p with
  | zero => simpa using lapBase46 hL p
  | succ j ih =>
    obtain ⟨C,hc,a⟩ := ih p
    obtain ⟨D,hd,b⟩ := ih p.diff
    refine ⟨C+D,by positivity,fun s hs => ?_⟩
    have t := b s hs
    rw [lapDiff46,norm_mul] at t
    have v := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm s) (norm_nonneg (lap46 p s)))
      (by positivity : 0 ≤ (1+|s.im|)^j)).trans t
    rw [pow_succ]
    linarith [a s hs]

theorem mellinRapid46 (hL : 0 ≤ L) (W : Window46 w) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re| ≤ L →
      (1+|s.im|)^j * ‖mellin (g46 w) s‖ ≤ C := by
  obtain ⟨C,a,z⟩ := lapRapid46 hL j W.test
  refine ⟨C,a,fun s hs => ?_⟩
  rw [logMellin46]
  exact z s hs

end Spec
end Estimate
end MX19
