import Shared51
open Finset Filter
noncomputable section
namespace MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}


def volume51 (H i : ℕ) : ℝ := (2*J H i:ℝ)*(T H*(2*J H i/MX48.cut H))*(2*T H)

theorem project (f : Frame H i d) (hs : Divs H)
    (S : Finset ℕ) (ha : ∀ j ∈ S, Axes H i X j) (hj : (S.card:ℝ) ≤ 2*J H i)
    (R : Finset ℤ) (w : ℤ → ℕ → ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (cost : ∀ r ∈ R, ∀ j ∈ S, ∀ v ∈ S, w r j v ≠ 0 →
      j ≠ v ∧ ¬j.Coprime v ∧ r ∣ (j:ℤ)-v ∧ |w r j v| ≤ B) :
    |∑ r ∈ R, ∑ j ∈ S, ∑ v ∈ S, w r j v| ≤ volume51 H i * B := by
  have ht : 0 ≤ T H := by unfold T;positivity
  have hc : 0 ≤ MX48.cut H := by unfold MX48.cut;positivity
  have pair (j : ℕ) (h₁ : j ∈ S) (v : ℕ) (h₂ : v ∈ S) :
      |∑ r ∈ R, w r j v| ≤ 2*T H*B := by
    by_cases he : j = v
    · have hz : ∀ r ∈ R, w r j v = 0 :=
        fun r h => by by_contra h';exact (cost r h j h₁ v h₂ h').1 he
      rw [sum_eq_zero hz,abs_zero];positivity
    let G := R.filter fun r => r ∣ (j:ℤ)-v
    have heq : (∑ r ∈ R, w r j v) = ∑ r ∈ G, w r j v := by
      symm
      apply sum_subset (filter_subset _ _)
      intro r hr hx
      by_contra hz
      exact hx (mem_filter.mpr ⟨hr,(cost r hr j h₁ v h₂ hz).2.2.1⟩)
    rw [heq]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _r ∈ G, B)
    · apply sum_le_sum
      intro r hr
      by_cases h : w r j v = 0
      · simpa [h] using hb
      exact (cost r (mem_filter.mp hr).1 j h₁ v h₂ h).2.2.2
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (r_shared f hs (ha j h₁) (ha v h₂) he R) hb
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _j ∈ S, T H*(2*J H i/MX48.cut H)*(2*T H*B))
  · apply sum_le_sum
    intro j h₁
    rw [sum_comm]
    let A := S.filter fun v => ¬j.Coprime v
    have heq : (∑ v ∈ S, ∑ r ∈ R, w r j v) = ∑ v ∈ A, ∑ r ∈ R, w r j v := by
      symm
      apply sum_subset (filter_subset _ _)
      intro v hv he
      apply sum_eq_zero
      intro r hr
      by_contra hz
      exact he (mem_filter.mpr ⟨hv,(cost r hr j h₁ v hv hz).2.1⟩)
    rw [heq]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun v hv => pair j h₁ v (mem_filter.mp hv).1)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (shared_count f hs (ha j h₁) S ha) (by positivity)
  rw [sum_const,nsmul_eq_mul,volume51]
  apply (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ T H*(2*J H i/MX48.cut H)*(2*T H*B))).trans
  exact le_of_eq (by ring)

end MX51
