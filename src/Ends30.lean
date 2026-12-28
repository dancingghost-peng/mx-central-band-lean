import Order30
import Energy30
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

open scoped Topology
def eunit (v : ℂ) :=
  Real.sqrt (((4*π)^2*‖JJ v 1‖^2 + ‖step30 v (JJ v) (JJ (v+1)) 1 + JJ v 1 / 2‖^2) *
    Real.exp ‖v^2-1/4‖)

theorem energy_unit {v : ℂ} (hv : -1/2 ≤ v.re) :
    Real.sqrt (eguard (j_radial hv) 1) = eunit v := by
  simp [eunit,eguard,en30,liftU,liftV,j_radial,ladder30,pl]

theorem j_tail {v : ℂ} (hv : -1/2 ≤ v.re) {y : ℝ} (hy : 1 ≤ y) :
    ‖JJ v y‖ ≤ eunit v * y^(-(1/2):ℝ) := by
  have h := energy_bound (j_radial hv) hy
  have hp := zero_lt_one.trans_le hy
  rw [liftU,norm_mul,pl_norm hp,energy_unit] at h
  norm_num at h
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact h

theorem eu_cont {v : ℂ} (hv : -1/2 < v.re) : ContinuousAt eunit v := by
  have a := (j_order hv zero_lt_one).continuousAt
  have b : ContinuousAt (fun u : ℂ => JJ (u+1) 1) v :=
    (j_order (v:=v+1) (by simp;linarith) zero_lt_one).continuousAt.comp (f:=fun u : ℂ => u+1)
      (show ContinuousAt (fun u : ℂ => u+1) v by fun_prop)
  unfold eunit step30
  fun_prop

theorem small_ub {S : Set ℂ} (hs : IsCompact S) (h : ∀ v ∈ S, -1/2 < v.re) :
    ∃ C : ℝ, ∀ v ∈ S, ∀ y : ℝ, 0 < y → y ≤ 1 → ‖JJ v y‖ ≤ C*y^v.re := by
  obtain ⟨L,hL⟩ := hs.exists_bound_of_continuousOn (continuousOn_id (s:=S))
  obtain ⟨M,hM⟩ := invbt L
  let f := fun q : ℂ × ℝ => pl (2*π) q.1 * PS q.1 (sqY q.2)
  have hc : ContinuousOn f (S ×ˢ Set.Icc 0 1) := by
    apply ContinuousOn.mul (by unfold pl;fun_prop)
    unfold PS
    refine continuousOn_tsum ?_ ((Real.summable_pow_div_factorial (2*(2*π)^2)).mul_left M) ?_
    · intro n
      have hj := (jc_diff n).continuous
      unfold sqY;fun_prop
    · intro n p hp
      refine jc_cost (h p.1 hp.1).le (hM _ (hL _ hp.1)) ?_ n
      have ha := hp.2.1
      have hb := hp.2.2
      rw [Complex.norm_of_nonneg (by unfold sqY;positivity),sqY]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity) hb) _
  obtain ⟨C,hC⟩ := (hs.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨C,fun v hv y hy h₁ => ?_⟩
  have e : pl (ray y) v = pl (2*π) v * pl y v := by
    rw [ray,pl,pl,pl,← Complex.exp_add,Real.log_mul (by positivity) hy.ne',Complex.ofReal_add,mul_add]
  rw [j_form v hy,e,mul_right_comm,norm_mul,pl_norm hy]
  exact mul_le_mul_of_nonneg_right (hC (v,y) ⟨hv,hy.le,h₁⟩) (by positivity)

end Spec

end Estimate
end MX19
