import Progressions23
import Deriv23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

open scoped SchwartzMap

def zz (n : ℤ) : ℝ := 1/(n:ℝ)^2
theorem zz_sum : Summable zz := Real.summable_one_div_int_pow.mpr (by decide)

def highFee (p : Test) (A R : ℝ) (m : ℕ) :=
  derivMass p (m+2) * A * (A/R)^m
theorem high_single (p : Test) {A R : ℝ} (hA : 0 < A) (hR : 0 < R)
    (m : ℕ) {i : ℤ} (hi : R ≤ |(i:ℝ)|) :
    ‖(A:ℂ)⁻¹ * 𝓕 p.f (i/A)‖ ≤ highFee p A R m * zz i := by
  have h := homogeneous p (m+2) (i/A)
  have h' : 0 < |(i:ℝ)| := hR.trans_le hi
  have hn : (i:ℝ) ≠ 0 := abs_pos.mp h'
  have h₁ : ((R/A)^m * (|(i:ℝ)|/A)^2) * ‖𝓕 p.f (i/A)‖ ≤ derivMass p (m+2) := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hA,pow_add] at h
    refine le_trans ?_ h
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hi hA.le) m)
      (sq_nonneg _)) (norm_nonneg _)
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA,highFee,
    zz,← sq_abs (i:ℝ)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ hA.le) (by positivity : 0 ≤ (A/R)^m))
    (by positivity : 0 ≤ 1/|(i:ℝ)|^2))
  exact le_of_eq (by field_simp; rw [mul_assoc,← mul_pow]; field_simp; simp)

theorem kl_trivial (u n : ℤ) (c : ℕ) : ‖signedKl u n c‖ ≤ (c:ℝ) := by
  unfold signedKl
  apply (norm_sum_le _ _).trans
  simp only [Circle.norm_coe,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card (filter_subset _ (range c))).trans (card_range c).le

theorem dual_single (p : Test) {g v : ℕ} (hg : 0 < g) (hv : 0 < v)
    (u n : ℤ) {R : ℝ} (hR : 0 < R) (m : ℕ) {i : ℤ} (hi : R ≤ |(i:ℝ)|) :
    ‖dual23 p g v u n i‖ ≤ (highFee p (g*v:ℕ) R m * zz i) * (g*v:ℕ) := by
  rw [dual23,norm_mul,norm_mul (↑(𝐞 _):ℂ) (signedKl ..),Circle.norm_coe,one_mul]
  have hx := high_single p (show (0:ℝ) < (g*v:ℕ) by positivity) hR m hi
  rw [Complex.ofReal_natCast] at hx
  exact mul_le_mul hx (kl_trivial _ _ _) (norm_nonneg _) ((norm_nonneg _).trans hx)

theorem high_cut {f : ℤ → ℂ} (J : Finset ℤ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : ℤ, i ∉ J → ‖f i‖ ≤ C*zz i) :
    Summable f ∧ ‖(∑' i : ℤ, f i) - ∑ i ∈ J, f i‖ ≤ C * ∑' i : ℤ, zz i := by
  let g := fun i => if i ∈ J then f i else 0
  have hg : Summable g := summable_of_ne_finset_zero (s:=J)
    (fun i hi => if_neg hi)
  have eg : ∑' i, g i = ∑ i ∈ J, f i := by
    rw [tsum_eq_sum (s:=J) (fun i hi => if_neg hi : ∀ i ∉ J, g i = 0)]
    exact sum_congr rfl fun _ hi => if_pos hi
  have hd (i : ℤ) : ‖f i - g i‖ ≤ |C| *zz i := by
    by_cases hi : i ∈ J
    · simp only [g,if_pos hi,sub_self,norm_zero,zz]; positivity
    · rw [show g i = 0 from if_neg hi,sub_zero]
      exact (h i hi).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by unfold zz; positivity))
  have hs := Summable.of_norm_bounded (zz_sum.mul_left |C|) hd
  have hf : Summable f := by simpa using hs.add hg
  refine ⟨hf,?_⟩
  rw [← eg, ← hf.tsum_sub hg,← tsum_mul_left]
  apply (norm_tsum_le_tsum_norm hs.norm).trans
  apply hs.norm.tsum_le_tsum _ (zz_sum.mul_left _)
  intro i
  by_cases hi : i ∈ J
  · simp only [g,if_pos hi,sub_self,norm_zero,zz]; positivity
  · simpa [g,hi] using h i hi
end MX19
