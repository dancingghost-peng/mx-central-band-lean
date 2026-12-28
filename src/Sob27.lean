import Leib27
import Dual27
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

variable {A B a : ℝ} {p : Test}
theorem scale_cost (ha : |a| ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hh : ∀ x ∈ tsupport p.f, Real.exp (-a*x) ≤ B)
    (hd : ∀ i ≤ 4, normD p i ≤ A) (i : ℕ) (hi : i ≤ 4) :
    normD (p.scale (-a)) i ≤ B*(16*A) := by
  have eq : (p.scale (-a)).f = p.f * weight 1 (-a) := by
    funext x
    simp [Test.scale,weight,Complex.ofReal_exp,mul_comm]
  have hv : ∀ x ∈ tsupport p.f, ‖weight 1 (-a) x‖ ≤ B := by
    intro x hx
    simpa [weight,Complex.norm_exp] using hh x hx
  apply (product_cost _ eq (show ‖-(a:ℂ)‖ ≤ 1 by simpa using ha) hv i).trans
  apply mul_le_mul_of_nonneg_left _ hB
  apply le_trans (b:= (1+1:ℝ)^i*A)
  · rw [add_pow,sum_mul]
    apply sum_le_sum
    intro j hj
    simp only [one_pow,mul_one,one_mul]
    exact mul_le_mul_of_nonneg_left (hd _ ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hi)) (by positivity)
  · apply mul_le_mul_of_nonneg_right _ hA
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1+1) hi).trans (by norm_num)

theorem sob4 (hA : 0 ≤ A) (hd : ∀ i ≤ 4, normD p i ≤ A) :
    sobCost p.sch 4 ≤ 1280*A := by
  have h (n : ℕ) (hn : n ≤ 4) : sob p.sch n ≤ 80*A := by
    unfold sob
    apply le_trans (b:= (2:ℝ)^n * ∑ _ ∈ range 1 ×ˢ range (n+1), A)
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro i hi
      obtain ⟨a,b⟩ := mem_product.mp hi
      have hz : i.1 = 0 := by simpa using a
      simp only [hz,pow_zero,one_mul,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hd i.2 ((Nat.le_of_lt_succ (mem_range.mp b)).trans hn)
    rw [sum_const,card_product,card_range,card_range,one_mul,nsmul_eq_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hA
    apply le_trans (b:=(2:ℝ)^4*↑(4+1:ℕ))
    · apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hn) _ (by positivity) (by positivity)
      exact_mod_cast Nat.add_le_add_right hn 1
    · norm_num
  rw [sobCost]
  apply (mul_le_mul_of_nonneg_left (max_le (h 0 (by decide)) (h 4 le_rfl))
    (by norm_num : 0 ≤ (2:ℝ)^4)).trans
  exact le_of_eq (by ring)

theorem fourth {g : ℝ → ℂ} {C : ℝ} (hi : Integrable (tilt a g))
    (hb : ∀ t, ‖𝓕 (tilt a g) t‖ ≤ C)
    (ha : |a| ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hh : ∀ x ∈ tsupport p.f, Real.exp (-a*x) ≤ B)
    (hd : ∀ i ≤ 4, normD p i ≤ A) :
    ‖pair p.f g‖ ≤ (20480*C*lineFee)*B*A := by
  have hc := (norm_nonneg _).trans (hb 0)
  apply (dual_price hi hb p).trans
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sob4 (by positivity) (scale_cost ha hA hB hh hd)) hc) line_nn).trans (by exact le_of_eq (by ring))

end Spec

end Estimate
end MX19
