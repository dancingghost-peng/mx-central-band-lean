import Primitive25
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


/-- The four terminal derivatives and every intervening differentiated
potential. D is 1+|t|. The companion derivatives are in log coordinates. -/
structure Ladder (n : ℕ) (U L D E : ℝ) (z : ℂ) where
  J : ℕ → ℕ → ℝ
  start : ∀ i ≤ 2*n+4, J 0 i ≤ U*D^i
  step : ∀ j < n, ∀ i, i+2*(j+1) ≤ 2*n+4 →
    J (j+1) i ≤ J j (i+2) + L^2*∑ h ∈ range (i+1), (i.choose h:ℝ)*2^(i-h)*J j h
  test : ∀ A : ℝ, 0 ≤ A → (∀ i ≤ 4, J n i ≤ A) → ‖z‖ ≤ U*E*A

variable {U L E D : ℝ} {z : ℂ} {n : ℕ}
theorem Ladder.bound (a : Ladder n U L D E z)
    (hu : 1+3^208 ≤ U) (hl : 1 ≤ L) (hd : 1 ≤ D)
    (_he : 0 ≤ E) (hn : n ≤ 102) :
    ‖z‖ ≤ (U^104*L^204*E)*D^208 := by
  have hu' : 1 ≤ U := by linarith
  have h (j i : ℕ) (hj : j ≤ n) (hi : i+2*j ≤ 2*n+4) :
      a.J j i ≤ U^(j+1)*L^(2*j)*D^(i+2*j) := by
    induction j generalizing i with
    | zero => simpa using a.start i (by omega)
    | succ j ih =>
      let B := U^(j+1)*L^(2*(j+1))*D^(i+2*(j+1))
      have hb : 0 ≤ B := by unfold B; positivity
      have hf : a.J j (i+2) ≤ B := by
        apply (ih _ (by omega) (by omega)).trans
        unfold B
        rw [show i+2+2*j = i+2*(j+1) by omega]
        gcongr; omega
      have ha (h : ℕ) (hh : h ∈ range (i+1)) : L^2*a.J j h ≤ B := by
        have := mem_range.mp hh
        apply (mul_le_mul_of_nonneg_left (ih h (by omega) (by omega)) (by positivity : 0 ≤ L^2)).trans
        unfold B
        rw [← mul_assoc,mul_left_comm (L^2),← pow_add,show 2+2*j = 2*(j+1) by omega]
        gcongr <;> omega
      apply (a.step j (by omega) i hi).trans
      have hs : ∑ h ∈ range (i+1), (i.choose h:ℝ)*2^(i-h) = (3:ℝ)^i := by
        rw [show (3:ℝ) = 1+2 by norm_num,add_pow]
        apply sum_congr rfl
        intro k _
        rw [one_pow,one_mul,mul_comm]
      apply le_trans (b:= B + (∑ h ∈ range (i+1), (i.choose h:ℝ)*2^(i-h))*B)
      · apply add_le_add hf
        rw [mul_sum,sum_mul]
        apply sum_le_sum
        intro k hk
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ha k hk) (by positivity)
      rw [hs,← one_add_mul]
      have hm : 1+(3:ℝ)^i ≤ U := le_trans (add_le_add le_rfl
        (pow_le_pow_right₀ (by norm_num) (by omega : i ≤ 208))) hu
      exact (mul_le_mul_of_nonneg_right hm hb).trans (le_of_eq (by unfold B; ring))
  apply (a.test (U^103*L^204*D^208) (by positivity) ?_).trans
  · exact le_of_eq (by ring)
  intro i hi
  apply (h n i le_rfl (by omega)).trans
  gcongr <;> omega

end Estimate
end MX19
