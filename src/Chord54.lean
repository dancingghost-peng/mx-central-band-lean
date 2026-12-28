import Harmonic54
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real

theorem chord {t : ℝ} (ht : |t| ≤ 1/2) : |t| ≤ ‖(𝐞 t:ℂ)-1‖ := by
  have h₁ : |2*π*t| ≤ π := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    nlinarith [pi_pos]
  have h₂ := Real.cos_le_one_sub_mul_cos_sq h₁
  rw [show 2/π^2*(2*π*t)^2 = 8*t^2 by field_simp;ring] at h₂
  have he : (𝐞 t:ℂ).re = cos (2*π*t) := by
    rw [fourierChar_apply]
    simpa using Complex.exp_ofReal_mul_I_re (2*π*t)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,Circle.norm_coe,map_one,mul_one,he]
  nlinarith

def nearInt (n j : ℕ) := min j (n-j)
theorem denom {n j l : ℕ} (hn : 0 < n) (_hm : l*j%n ≠ 0) :
    (nearInt n (l*j%n):ℝ)/n ≤ ‖(𝐞 (-((j:ℝ)*l)/n):ℂ)-1‖ := by
  let r := l*j%n
  have hr : r < n := Nat.mod_lt _ hn
  have he : (𝐞 (-((j:ℝ)*l)/n):ℂ) = (𝐞 (-(r:ℝ)/n):ℂ) := by
    have hc : (r:ℝ)+n*(↑(l*j/n):ℝ) = l*(j:ℝ) := by exact_mod_cast Nat.mod_add_div (l*j) n
    rw [show -((j:ℝ)*l)/n = -(r:ℝ)/n+((-(l*j/n:ℕ):ℤ):ℝ) by
      rw [Int.cast_neg,Int.cast_natCast];field_simp;linarith,character_period]
  rw [he]
  change ((min r (n-r):ℕ):ℝ)/n ≤ _
  by_cases h : r ≤ n-r
  · rw [min_eq_left h]
    have hh : |-(r:ℝ)/n| ≤ 1/2 := by
      rw [abs_div,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
      field_simp
      exact_mod_cast (by omega : r*2 ≤ n)
    simpa [abs_div] using chord hh
  rw [min_eq_right (le_of_not_ge h)]
  have hh : |((n-r:ℕ):ℝ)/n| ≤ 1/2 := by
    rw [abs_of_nonneg (by positivity)];field_simp
    exact_mod_cast (by omega : (n-r)*2 ≤ n)
  have hd := chord hh
  rw [abs_of_nonneg (by positivity),show ((n-r:ℕ):ℝ)/n = -(r:ℝ)/n+((1:ℤ):ℝ) by
    rw [Nat.cast_sub hr.le];push_cast;field_simp;ring,character_period] at hd
  rw [Nat.cast_sub hr.le]
  apply le_trans (le_of_eq ?_) hd
  push_cast;field_simp;ring

end MX54
