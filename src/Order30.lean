import JDer30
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


namespace Spec
open Set

open Metric
theorem jc_diff (n : ℕ) : Differentiable ℂ (fun v => jConst v n) := by
  have h : Differentiable ℂ (fun v => (Complex.Gamma (jOrder v n))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp (show Differentiable ℂ (fun v => jOrder v n)
      by unfold jOrder;fun_prop)
  simp only [jConst,div_eq_mul_inv,mul_inv]
  exact (h.const_mul _).const_mul _

theorem invbt (L : ℝ) : ∃ M : ℝ, ∀ v : ℂ, ‖v‖ ≤ L → ‖(Complex.Gamma (1+v))⁻¹‖ ≤ M := by
  have h : Continuous (fun v : ℂ => (Complex.Gamma (1+v))⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop : Continuous (fun v : ℂ => 1+v))
  obtain ⟨M,e⟩ := (isCompact_closedBall (0:ℂ) L).exists_bound_of_continuousOn h.continuousOn
  exact ⟨M,fun v hv => e v (by simpa using hv)⟩

theorem ps_control {v : ℂ} (hv : -1/2 < v.re) (z : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n : ℕ, ∀ w ∈ ball v r, ‖jConst w n*z^n‖ ≤ u n := by
  let r := v.re+1/2
  obtain ⟨M,h⟩ := invbt (r+‖v‖)
  refine ⟨r,by unfold r;linarith,_,(Real.summable_pow_div_factorial (2*‖z‖)).mul_left M,?_⟩
  intro n w hw
  rw [mem_ball,dist_eq_norm] at hw
  have he := (abs_le.mp ((Complex.abs_re_le_norm (w-v)).trans hw.le)).1
  rw [Complex.sub_re] at he
  exact jc_cost (by unfold r at *;linarith) (h w (by linarith [norm_le_norm_sub_add w v])) le_rfl n

theorem ps_order {v : ℂ} (hv : -1/2 < v.re) (z : ℂ) :
    DifferentiableAt ℂ (fun w => PS w z) v := by
  obtain ⟨r,hr,u,hs,h⟩ := ps_control hv z
  have e := Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun n w => jConst w n*z^n) hs (fun n => ((jc_diff n).mul_const _).differentiableOn)
    isOpen_ball h
  exact e.differentiableAt (ball_mem_nhds _ hr)

theorem j_order {v : ℂ} (hv : -1/2 < v.re) {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℂ (fun w => JJ w y) v := by
  simp_rw [j_form _ hy]
  exact (show DifferentiableAt ℂ (fun w => pl (ray y) w) v by unfold pl;fun_prop).mul
    (ps_order hv _)

end Spec

end Estimate
end MX19
