import Gamma29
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
theorem contours29 : BK65 := from_positive stirling29 series_bk6.feed

theorem ratio29 {s : ℂ} (hs : s.re ∈ Set.Icc (-7) 1) (v : ℝ) :
    ‖quotient s v‖ ≤ (enlarged G29)^3*(2*cap v)^20 * cap s.im^(s.re-1) :=
  quotient_price stirling29 hs v

theorem line29 {T : ℝ} (ht : 1 ≤ T) {s : ℂ} (hs : s.re ∈ Set.Icc (-7) 1) :
    Integrable (integrand T s) ∧
    ‖mell T s‖ ≤ (priceM (enlarged G29)*T^184*cap s.im^(s.re-1))*lineFee := by
  refine ⟨?_,mell_bound ht stirling29 hs⟩
  have h : Measurable (integrand T s) := by
    have he : integrand T s = fun v => facM s (tau v)*baseW T (tau v) :=
      funext fun v => (linkM T s v).symm
    rw [he]
    have mg := measGamma
    unfold facM baseW heatW reg plusV minusV tau
    fun_prop
  apply ((integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=4) (by norm_num)).const_mul
    (priceM (enlarged G29)*T^184*cap s.im^(s.re-1))).mono' h.aestronglyMeasurable
  exact Filter.Eventually.of_forall (integrand_cost ht stirling29 hs)

def fund29 := 2*priceM (enlarged G29)*lineFee
theorem all_growth {T : ℝ} (ht : 1 ≤ T)
    (y : ℝ) (hy : y ∈ Set.Icc 0 MX18.height) (t : ℝ) :
    ‖MX18.row (symbolM T) y t‖ ≤ fund29*T^184*(1+|t|)^(-(4*π*y)) := by
  let s := coordM (t+(y:ℂ)*Complex.I)
  have hr : s.re = 1-4*π*y := by simp [s,coords]
  have hi : s.im = 4*π*t := by simp [s,coords]
  have h := mell_bound ht stirling29 (s:=s) (hr.symm ▸ strip_coord hy)
  have he : cap t ≤ cap (4*π*t) := by
    unfold cap;rw [abs_mul,abs_of_pos (by positivity : 0 < 4*π)]
    exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (by have := Real.two_le_pi;linarith))
  have hb := Real.rpow_le_rpow_of_nonpos (cap_pos t) he
    (by have := hy.1; exact neg_nonpos.mpr (by positivity) : -(4*π*y) ≤ 0)
  have hp : 0 ≤ priceM (enlarged G29) := by have := stirling29.nn;unfold priceM admFee gc;positivity
  rw [hr,hi,show 1-4*π*y-1 = -(4*π*y) by ring] at h
  rw [MX18.row,symbolM,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  have u := line_nn
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ fund29*T^184 by unfold fund29;positivity))
  unfold fund29
  exact le_of_eq (by ring)

theorem mellin29 {T : ℝ} (ht : 1 ≤ T) :
    MellinData (logKernel T) (symbolM T) (fund29*T^184) := by
  have h := contours29 _ ht (first_kind ht)
  refine ⟨?_,damp_int ht actualPoisson h.smooth h.small (neg_int ht stirling29),
    same_row _ h.anchor,?_,?_,all_growth ht⟩
  · have := h.smooth.continuous;unfold damp;fun_prop
  · apply DifferentiableOn.const_mul
    apply h.holo.comp (show DifferentiableOn ℂ coordM _ from
      (show Differentiable ℂ coordM by unfold coordM;fun_prop).differentiableOn)
    intro z hz
    have ha := strip_coord (y:=z.im) hz
    have re : (coordM z).re = 1-4*π*z.im := by simp [coordM];ring
    change (coordM z).re ∈ Set.Ioo (-10) 102
    rw [re];constructor <;> linarith [ha.1,ha.2]
  · have := stirling29.nn;have h0 := line_nn;have ht' := zero_lt_one.trans_le ht;unfold fund29 priceM admFee gc;positivity


theorem shell_data29 (j : ℕ) :
    MellinData (logKernel (4*2^j)) (symbolM (4*2^j))
      (chargeM (enlarged G29)*((2:ℝ)^j)^184) :=
  actualMellin stirling29 contours29 j

end Spec

end Estimate
end MX19
