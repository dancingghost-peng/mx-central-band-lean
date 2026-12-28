import Coord27
import Negative27
import Poisson27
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
structure FirstKind (T : ℝ) : Prop where
  realAxis : ∀ x : ℝ, hk T x = (testT T x:ℂ)
  even : ∀ z : ℂ, hk T (-z) = hk T z
  entire : Differentiable ℂ (hk T)
  zero : ∀ m : ℕ, (m:ℝ)+1/2 < 10 → hk T (((m:ℂ)+1/2)*Complex.I) = 0
  decay : ∀ {z : ℂ}, |z.im| < 10 → ‖hk T z‖ * (1+‖z‖)^102 ≤ admFee*T^184

theorem first_kind {T : ℝ} (ht : 1 ≤ T) : FirstKind T :=
  ⟨hk_real T,hk_even T,hk_analytic T,hk_zero T,hk_bound ht⟩

/-- External contour identities for the single test, without decay or uniformity claims. -/
structure Contours (T : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (logKernel T)
  small : Shift4 T
  holo : DifferentiableOn ℂ (mell T) {s | s.re ∈ Set.Ioo (-10) 102}
  anchor : ∀ s : ℂ, s.re = -7 → mell T s = ∫ y in Set.Ioi (0:ℝ), physical T s y

def BK65 := ∀ T : ℝ, 1 ≤ T → FirstKind T → Contours T

theorem strip_coord {y : ℝ} (hy : y ∈ Set.Icc 0 MX18.height) :
    1-4*π*y ∈ Set.Icc (-7) 1 := by
  have h := hy.2
  rw [MX18.height,le_div_iff₀ Real.pi_pos] at h
  constructor <;> nlinarith [hy.1,Real.pi_pos]

theorem shellT (j : ℕ) : 1 ≤ 4*(2:ℝ)^j := one_le_mul_of_one_le_of_one_le
  (by norm_num) (one_le_pow₀ (by norm_num))

theorem shell_growth {K : ℝ} (st : Stirling K) (j : ℕ)
    (y : ℝ) (hy : y ∈ Set.Icc 0 MX18.height) (t : ℝ) :
    ‖MX18.row (symbolM (4*2^j)) y t‖ ≤ chargeM K*((2:ℝ)^j)^184*(1+|t|)^(-(4*π*y)) := by
  let s := coordM (t+(y:ℂ)*Complex.I)
  have hr : s.re = 1-4*π*y := by simp [s,coords]
  have hi : s.im = 4*π*t := by simp [s,coords]
  have h := mell_bound (shellT j) st (s:=s) (hr.symm ▸ strip_coord hy)
  have he : cap t ≤ cap (4*π*t) := by
    unfold cap;rw [abs_mul,abs_of_pos (by positivity : 0 < 4*π)]
    exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (by have := Real.two_le_pi;linarith))
  have hb := Real.rpow_le_rpow_of_nonpos (cap_pos t) he
    (by have := hy.1; exact neg_nonpos.mpr (by positivity) : -(4*π*y) ≤ 0)
  have hp : 0 ≤ priceM K := by have := st.nn;unfold priceM admFee gc;positivity
  rw [hr,hi,show 1-4*π*y-1 = -(4*π*y) by ring] at h
  rw [MX18.row,symbolM,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  have u := line_nn
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ chargeM K*((2:ℝ)^j)^184 by unfold chargeM;positivity))
  unfold chargeM
  rw [mul_pow];exact le_of_eq (by ring)

theorem actualMellin {K : ℝ} (st : Stirling K) (bk : BK65) (j : ℕ) :
    MellinData (logKernel (4*2^j)) (symbolM (4*2^j)) (chargeM K*((2:ℝ)^j)^184) := by
  have h := bk _ (shellT j) (first_kind (shellT j))
  refine ⟨?_,damp_int (shellT j) actualPoisson h.smooth h.small (neg_int (shellT j) st),
    same_row _ h.anchor,?_,?_,shell_growth st j⟩
  · have := h.smooth.continuous;unfold damp;fun_prop
  · apply DifferentiableOn.const_mul
    apply h.holo.comp (show DifferentiableOn ℂ coordM _ from
      (show Differentiable ℂ coordM by unfold coordM;fun_prop).differentiableOn)
    intro z hz
    have ha := strip_coord (y:=z.im) hz
    have re : (coordM z).re = 1-4*π*z.im := by simp [coordM];ring
    change (coordM z).re ∈ Set.Ioo (-10) 102
    rw [re];constructor <;> linarith [ha.1,ha.2]
  · have := st.nn;have h0 := line_nn;unfold chargeM priceM admFee gc;positivity

end Spec

end Estimate
end MX19
