import Pair23
import Param23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open scoped SchwartzMap RealInnerProductSpace


def residueNum (r a : ℤ) := if 0 ≤ r then a else -a

theorem residue_ratio (r a : ℤ) :
    (a:ℝ)/r = (residueNum r a:ℝ)/r.natAbs := by
  have h : (r.natAbs:ℝ) = |(r:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [h,residueNum]
  split
  · rename_i he; rw [abs_of_nonneg (by exact_mod_cast he : (0:ℝ) ≤ r)]
  · rename_i he; rw [abs_of_neg (by exact_mod_cast lt_of_not_ge he : (r:ℝ)<0),Int.cast_neg,
      neg_div_neg_eq]

theorem signed_shift (r a u : ℤ) (l v : ℕ)
    (hr : r ≠ 0) (hv : 0 < v) (hu : (v:ℤ) ∣ r*u-1) (ha : r ∣ (v:ℤ)*a-1) :
    (𝐞 (-(l:ℝ)*u/v):ℂ) =
      (𝐞 ((residueNum r a:ℝ)/r.natAbs*l):ℂ) * (𝐞 (-(l:ℝ)/(r*v)):ℂ) := by
  obtain ⟨t,ht⟩ := phase_shift (l:ℤ) hr (show (v:ℤ) ≠ 0 by omega) hu ha
  simp only [Int.cast_natCast] at ht
  rw [ht,character_period,← residue_ratio,← Circle.coe_mul,← AddChar.map_add_eq_mul]
  congr 2
  ring

theorem reverse_kl (n l : ℤ) (c : ℕ) :
    star (signedKl n (-l) c) = signedKl (-n) l c := by
  rw [signedKl,signedKl,star_sum]
  apply sum_congr rfl
  intro z _
  rw [← opposite,Int.cast_neg,Int.cast_neg]
  congr 2
  ring

theorem reverse_dual (p : Test) (b v : ℕ) (u n l : ℤ) :
    star (dual23 p b v u n (-l)) = dual23 p.dual b v u (-n) l := by
  have hf (x : ℝ) : star (𝓕 p.f (-x)) = 𝓕 p.dual.f x := by
    simp only [Real.fourier_real_eq,Circle.smul_def,smul_eq_mul,mul_neg,neg_neg]
    rw [Complex.star_def,← integral_conj]
    apply integral_congr_ae
    filter_upwards with y
    change star (_ * _) = _
    rw [star_mul,opposite,mul_comm]
    rfl
  simp only [dual23,star_mul,star_inv₀,star_natCast,Int.cast_neg,neg_neg,neg_div,hf,
    reverse_kl,← opposite]
  rw [neg_mul (l:ℝ),neg_div]
  ring
end MX19
