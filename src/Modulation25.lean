import Special24
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


open MX18.Test
theorem mass_int (p : Test) : Integrable (fun u => ‖p.f u‖^2) :=
  (p.sch.memLp (↑(2:ℕ)) volume).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)

theorem combine_cost (n : ℕ) (u p q : Test) (c : ℂ)
    (he : ∀ x, u.f x = p.f x + c*q.f x) :
    u.cost n ≤ 2*(p.cost n + ‖c‖^2*q.cost n) := by
  induction n generalizing u p q with
  | zero =>
    simp only [Test.cost, Test.mass]
    rw [← integral_const_mul,← integral_add (mass_int p) ((mass_int q).const_mul _),
      ← integral_const_mul]
    apply integral_mono (mass_int u) (((mass_int p).add ((mass_int q).const_mul _)).const_mul _)
    intro x
    simp only [Pi.add_apply]
    rw [he]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
    rw [norm_mul]
    nlinarith only [sq_nonneg (‖p.f x‖ - ‖c‖*‖q.f x‖)]
  | succ n ih =>
    have h (x : ℝ) : u.down.f x = p.down.f x + c*q.down.f x := by
      simp only [down,he]
      ring
    have g (x : ℝ) : u.down.diff.f x = p.down.diff.f x + c*q.down.diff.f x := by
      have d := (p.down.sm.differentiable (by simp) x).hasDerivAt.add
        ((q.down.sm.differentiable (by simp) x).hasDerivAt.const_mul c)
      change deriv u.down.f x = _
      rw [show u.down.f = fun y => p.down.f y + c*q.down.f y from funext h]
      exact d.deriv
    simp only [Test.cost]
    linarith only [ih _ _ _ h,ih _ _ _ g]

theorem shift_down (p : Test) (Y t : ℝ) :
    (pshift p Y t).down = pshift p.down Y t := by
  have hz (p q : Test) (e : p.f = q.f) : p = q := by cases p; cases q; congr
  apply hz
  funext x
  simp only [down,pshift]
  ring

theorem shift_diff (p : Test) (Y t x : ℝ) :
    (pshift p Y t).diff.f x = (pshift p.diff Y t).f x +
      (Test.κ * ((-(t/2):ℝ):ℂ)) * (pshift p Y t).f x := by
  have hd := (((hasDerivAt_id' x).const_add (Real.log Y)).div_const 2).const_mul t
  have he := (Real.hasDerivAt_fourierChar _).scomp x hd.neg
  have hp := (p.sm.differentiable (by simp) x).hasDerivAt
  refine (he.mul hp).deriv.trans ?_
  simp only [pshift,Test.diff,Pi.neg_apply,Function.comp_apply,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_ofNat,Test.κ]
  ring

theorem shift_bound (n : ℕ) (p : Test) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ Y t V : ℝ, 1+|t| ≤ V → (pshift p Y t).cost n ≤ A*V^(2*n) := by
  induction n generalizing p with
  | zero =>
    refine ⟨p.mass,integral_nonneg fun _ => by positivity,?_⟩
    intro Y t V _
    simp only [Test.cost,Test.mass,pshift,norm_mul,Circle.norm_coe,one_mul,mul_zero,pow_zero,mul_one,le_refl]
  | succ n ih =>
    obtain ⟨A,ha,h⟩ := ih p.down
    obtain ⟨B,hb,g⟩ := ih p.down.diff
    refine ⟨2*(A+2*(B+‖Test.κ‖^2*A)),by positivity,?_⟩
    intro Y t V hv
    have hV : 1 ≤ V := by linarith [abs_nonneg t]
    have h₁ : ‖Test.κ * ((-(t/2):ℝ):ℂ)‖ ≤ ‖Test.κ‖*V := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg t]) (norm_nonneg _)
    have h₂ := pow_le_pow_right₀ hV (show 2*n ≤ 2*(n+1) by omega)
    rw [Test.cost,shift_down,mul_assoc (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (add_le_add (h Y t V hv) (combine_cost n _ _ _ _ (shift_diff p.down Y t))).trans
    have h₃ := (mul_le_mul_of_nonneg_left (h Y t V hv)
      (sq_nonneg ‖Test.κ * ((-(t/2):ℝ):ℂ)‖)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (by positivity))
    have h₄ : (‖Test.κ‖*V)^2*(A*V^(2*n)) = ‖Test.κ‖^2*A*V^(2*(n+1)) := by ring
    rw [h₄] at h₃
    linarith only [h₃,(g Y t V hv).trans (mul_le_mul_of_nonneg_left h₂ hb),
      mul_le_mul_of_nonneg_left h₂ ha]

end Estimate
end MX19
