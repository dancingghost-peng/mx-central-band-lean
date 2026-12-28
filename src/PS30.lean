import JCoef30
import Mathlib.Analysis.Complex.LocallyUniformLimit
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
open Metric
theorem up30 {v : ℂ} (h : -1/2 ≤ v.re) : -1/2 ≤ (v+1).re := by simp;linarith
theorem ps_der {v : ℂ} (h : -1/2 ≤ v.re) (z : ℂ) :
    HasDerivAt (PS v) (-PS (v+1) z) z := by
  let R := ‖z‖ + 1
  let M := ‖(Complex.Gamma (1+(v+1)))⁻¹‖
  have hz : z ∈ ball (0:ℂ) R := by simp [R]
  have he : PS v = fun x => jConst v 0 + ∑' n : ℕ, jConst v (n+1) * x^(n+1) := by
    funext x;rw [PS,(ps_sum h x).tsum_eq_zero_add,pow_zero,mul_one]
  rw [he]
  have d := hasDerivAt_tsum_of_isPreconnected
    (g:=fun n : ℕ => fun x : ℂ => jConst v (n+1)*x^(n+1))
    (g':=fun n : ℕ => fun x : ℂ => -(jConst (v+1) n*x^n))
    ((Real.summable_pow_div_factorial (2*R)).mul_left M)
    isOpen_ball (convex_ball _ _).isPreconnected
    (by
      intro n x _
      convert! (((hasDerivAt_id' x).pow (n+1)).const_mul (jConst v (n+1))) using 1
      rw [Nat.add_sub_cancel_right,Nat.cast_add,Nat.cast_one]
      linear_combination -x^n * jc_rec30 v n)
    (by
      intro n x hx
      rw [norm_neg]
      exact jc_cost (up30 h) le_rfl (le_of_lt (by simpa using hx : ‖x‖ < R)) n)
    hz ((summable_nat_add_iff 1).mpr (ps_sum h z)) hz
  rw [tsum_neg] at d
  exact d.const_add _

theorem ps_rel {v : ℂ} (h : -1/2 ≤ v.re) (z : ℂ) :
    PS v z = (v+1)*PS (v+1) z - z * PS (v+1+1) z := by
  let g := fun n : ℕ => (v+1)*(jConst (v+1) n*z^n) - jConst v n*z^n
  have hs : Summable g := ((ps_sum (up30 h) z).mul_left (v+1)).sub (ps_sum h z)
  have e : (v+1)*PS (v+1) z - PS v z = z * PS (v+1+1) z := by
    rw [PS,PS,PS,← tsum_mul_left,← (((ps_sum (up30 h) z).mul_left (v+1)).tsum_sub (ps_sum h z)),
      ← tsum_mul_left]
    change ∑' n, g n = _
    have eg : g 0 = 0 := by
      unfold g;rw [pow_zero,mul_one,mul_one,← jc_rec31 h 0];push_cast;ring
    rw [hs.tsum_eq_zero_add,eg,zero_add]
    apply tsum_congr
    intro n
    unfold g
    rw [← jc_rec31 h (n+1),Nat.cast_add,Nat.cast_one,pow_succ]
    linear_combination -z^n*z * jc_rec30 (v+1) n
  linear_combination -e

end Spec

end Estimate
end MX19
