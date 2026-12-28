import Rates60
import Limit60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

structure Large (H : ℕ) : Prop where
  big : 64 ≤ (H:ℝ)
  logs : 32*(logScale H)^20*(H:ℝ)^MX49.α ≤ speed H
  drift : 5*(H:ℝ)^(2/1000000000:ℝ)+1 ≤ window H
  budget : 80*π*Real.sqrt (3*speed H*window H) ≤ slack eps H

theorem grow {a b : ℝ} (h : a < b) (C : ℝ) (m : ℕ) :
    ∀ᶠ H : ℕ in atTop, C*Real.log H^m*(H:ℝ)^a ≤ (H:ℝ)^b := by
  filter_upwards [slow_log (show 0 < (b-a)*600 by linarith) C m,
    eventually_ge_atTop (1:ℕ)] with H hH hp
  have hr : 0 < (H:ℝ) := by exact_mod_cast hp
  apply (mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ (H:ℝ)^a)).trans
  rw [slack,←Real.rpow_add hr,show (b-a)*600/600+a=b by ring]

theorem large : ∀ᶠ H : ℕ in atTop, Large H := by
  filter_upwards [eventually_ge_atTop (64:ℕ),
    grow (show MX49.α < (1/1000000000:ℝ) by unfold MX49.α;norm_num) (32*2^20) 20,
    grow (show (2/1000000000:ℝ)<1/100000000 by norm_num) 6 0,
    grow (show ((1/1000000000:ℝ)+1/100000000)*(1/2) < eps/600 by unfold eps;norm_num)
      (80*π*Real.sqrt 3) 0] with H hh ha hb hc
  have hx : 64 ≤ (H:ℝ) := by exact_mod_cast hh
  have hp : 0 < (H:ℝ) := by linarith
  have ht : 1 ≤ (H:ℝ) := by linarith
  simp only [pow_zero,mul_one] at hb hc
  refine ⟨hx,?_,?_,?_⟩
  · have hl : logScale H ≤ 2*Real.log H := by
      rw [logScale,log_mul (by norm_num) hp.ne']
      linarith [log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ (H:ℝ) by linarith)]
    have hz : 0 ≤ logScale H := log_nonneg (by linarith : 1 ≤ 2*(H:ℝ))
    apply le_trans _ ha
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_assoc,←mul_pow]
    gcongr
  · have hs := Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 2/1000000000)
    unfold window; linarith
  · unfold speed window slack
    rw [mul_assoc 3,Real.sqrt_mul (by norm_num),←Real.rpow_add hp,Real.sqrt_eq_rpow ((H:ℝ)^((1/1000000000:ℝ)+1/100000000)),
      ←Real.rpow_mul hp.le,←mul_assoc]
    exact hc

end MX60
