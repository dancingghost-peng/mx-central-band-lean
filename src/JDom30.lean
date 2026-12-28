import Ends30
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

def env30 (d a y : ℝ) := if y ≤ 1 then y^(d+a-1) else y^(a-1-1/2)
theorem env_int {d a : ℝ} (hd : 0 < a+d) (ha : a < 1/2) :
    IntegrableOn (env30 d a) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num),integrableOn_union]
  constructor
  · have he := (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1)
      (show -1 < d+a-1 by linarith))
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp he).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [env30,if_pos hy.2]
  · apply (integrableOn_Ioi_rpow_of_lt (show a-1-1/2 < -1 by linarith) zero_lt_one).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [env30,if_neg (not_le.mpr hy)]

theorem j_meas (v s : ℂ) : AEStronglyMeasurable (densityM (JJ v) s)
    (volume.restrict (Set.Ioi 0)) := by
  have m : Measurable (fun y : ℝ => pl (ray y) v * PS v (sqY y)) := by
    unfold PS
    apply Measurable.mul (by unfold pl ray;fun_prop)
    apply Measurable.tsum;intro n;unfold sqY;fun_prop
  have u : Measurable (densityM (fun y => pl (ray y) v * PS v (sqY y)) s) := by
    unfold densityM
    exact (m.mul (by fun_prop)).div (by fun_prop)
  apply u.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y h
  rw [densityM,densityM,j_form v h]

theorem j_major {S : Set ℂ} (hs : IsCompact S) {d : ℝ} (hd : -1/2 < d)
    (h : ∀ v ∈ S, d ≤ v.re) (s : ℂ) :
    ∃ C : ℝ, ∀ v ∈ S, ∀ y : ℝ, 0 < y → ‖densityM (JJ v) s y‖ ≤ C*env30 d s.re y := by
  obtain ⟨C,hC⟩ := small_ub hs (fun v hv => hd.trans_le (h v hv))
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn (f:=eunit)
    (fun v hv => (eu_cont (hd.trans_le (h v hv))).continuousWithinAt)
  refine ⟨max C M,fun v hv y hy => ?_⟩
  have h1 : ‖JJ v y‖ ≤ max C M * y^(if y ≤ 1 then d else -(1/2:ℝ)) := by
    split
    next u =>
      apply (hC v hv y hy u).trans
      have hp := (norm_nonneg _).trans (hM v hv)
      apply (mul_le_mul_of_nonneg_right (le_max_left C M) (by positivity : 0 ≤ y^v.re)).trans
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hy u (h v hv))
        (hp.trans (le_max_right _ _))
    next u =>
      apply (j_tail (hd.le.trans (h v hv)) (le_of_not_ge u)).trans
      exact mul_le_mul_of_nonneg_right ((Real.le_norm_self _).trans ((hM v hv).trans
        (le_max_right _ _))) (by positivity)
  change ‖JJ v y * pl y s / (y:ℂ)‖ ≤ _
  rw [norm_div,norm_mul,pl_norm hy,Complex.norm_of_nonneg hy.le]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hy.le).trans
  rw [mul_assoc,← Real.rpow_add hy,mul_div_assoc,← Real.rpow_sub_one hy.ne',env30]
  split
  · exact le_rfl
  · exact le_of_eq (by ring_nf)

end Spec

end Estimate
end MX19
