import Tails23
import Charts19
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

open MX
variable {C : Finset Four} {Q : Finset ℕ}

theorem fee_nonneg (p : Test) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (m : ℕ) :
    0 ≤ highFee p A R m := by
  have hs := derivMass_nonneg p (m+2)
  unfold highFee
  positivity

theorem dual_cut (p : Test) {g v : ℕ} (hg : 0 < g) (hv : 0 < v)
    (u n : ℤ) {R : ℝ} (hR : 0 < R) (m : ℕ)
    (J : Finset ℤ) (hj : ∀ i ∉ J, R ≤ |(i:ℝ)|) :
    Summable (dual23 p g v u n) ∧
    ‖(∑' i : ℤ, dual23 p g v u n i) - ∑ i ∈ J, dual23 p g v u n i‖ ≤
    highFee p (g*v:ℕ) R m * (g*v:ℕ) * ∑' i : ℤ, zz i := by
  refine high_cut J (mul_nonneg (fee_nonneg p (by positivity) hR m) (by positivity)) ?_
  intro i hi
  rw [mul_right_comm]
  exact dual_single p hg hv u n hR m (hj i hi)

def partialHigh (X q y : ℕ) (p : Test) (J : Finset ℤ) :=
  ∑ i ∈ J, if i = 0 then (0:ℂ) else freqTerm p q (root X q y) i

theorem first_cut (p : Test) {q : ℕ} (hq : 0 < q) (X y : ℕ) {R : ℝ}
    (hR : 0 < R) (m : ℕ) (J : Finset ℤ) (hj : ∀ i ∉ J, R ≤ |(i:ℝ)|) :
    ‖high X q y p - partialHigh X q y p J‖ ≤
    highFee p q R m * ∑' i : ℤ, zz i := by
  apply (high_cut (f:=fun i => if i = 0 then (0:ℂ) else freqTerm p q (root X q y) i)
    J (fee_nonneg p (by positivity : (0:ℝ) < q) hR m) ?_).2
  intro i hi
  have hi' : i ≠ 0 := by
    intro he
    have h := hj _ hi
    rw [he,Int.cast_zero,abs_zero] at h
    exact hR.not_ge h
  rw [if_neg hi',freqTerm,norm_mul,Circle.norm_coe,mul_one]
  exact high_single p (by positivity) hR m (hj i hi)

def truncated (h : Cover C Q) (p : Test) (X R : ℕ) (t : Node) (J : Finset ℤ) :=
  ∑ u ∈ choices (shortAxis C) h.qs R t,
    (h.ψ₀ u.2:ℂ)*partialHigh X u.2 (t.2.1%u.2) p J
def truncFee (h : Cover C Q) (p : Test) (R : ℕ) (t : Node) (m : ℕ) (A : ℝ) :=
  ∑ u ∈ choices (shortAxis C) h.qs R t, |h.ψ₀ u.2| *
    (highFee p u.2 A m * ∑' i : ℤ, zz i)

theorem trunc_line (h : Cover C Q) (p : Test) (hp : Smooth h p) (X R : ℕ) (t : Node)
    {A : ℝ} (hA : 0 < A) (m : ℕ) (J : Finset ℤ) (hj : ∀ i ∉ J, A ≤ |(i:ℝ)|) :
    ‖innerLine h p X R t - truncated h p X R t J‖ ≤ truncFee h p R t m A := by
  rw [innerLine,truncated,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro u hu
  have hq := hp.1 _ (mem_product.mp (mem_filter.mp hu).1).2
  rw [wave,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (first_cut p (by omega) X _ hA m J hj) (abs_nonneg _)

theorem trunc_sq (h : Cover C Q) (p : Test) (hp : Smooth h p) (X R : ℕ)
    (T : Finset Node) (W : Node → ℝ) (hw : ∀ t ∈ T, 0 ≤ W t)
    {A : ℝ} (hA : 0 < A) (m : ℕ) (J : Finset ℤ) (hj : ∀ i ∉ J, A ≤ |(i:ℝ)|) :
    enlarged h p X R T W ≤
      2*(∑ t ∈ T, W t * ‖truncated h p X R t J‖^2) +
      2*(∑ t ∈ T, W t * (truncFee h p R t m A)^2) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  have hh := (norm_le_norm_sub_add (innerLine h p X R t) (truncated h p X R t J)).trans
    (add_le_add_left (trunc_line h p hp X R t hA m J hj) _)
  have ha := pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hb : ‖innerLine h p X R t‖^2 ≤
      2*‖truncated h p X R t J‖^2+2*(truncFee h p R t m A)^2 := by
    nlinarith [sq_nonneg (‖truncated h p X R t J‖-truncFee h p R t m A)]
  exact (mul_le_mul_of_nonneg_left hb (hw t ht)).trans (le_of_eq (by ring))
end MX19
