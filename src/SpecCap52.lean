import SpecRow52
open Finset Filter
noncomputable section
namespace MX52A
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50 MX52
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}

def volume52 (H i : ℕ) : ℝ := (2*J H i:ℝ)*(2*J H i)*(2*T H)

theorem project (f : Frame H i d) (hs : Divs H)
    (S : Finset ℕ) (ha : ∀ j ∈ S, Axes H i X j) (hj : (S.card:ℝ) ≤ 2*J H i)
    (R : Finset ℤ) (w : ℤ → ℕ → ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (cost : ∀ r ∈ R, ∀ j ∈ S, ∀ v ∈ S, w r j v ≠ 0 →
      j ≠ v ∧ r ∣ (j:ℤ)-v ∧ |w r j v| ≤ B) :
    |∑ r ∈ R, ∑ j ∈ S, ∑ v ∈ S, w r j v| ≤ volume52 H i * B := by
  have ht : 0 ≤ T H := by unfold T;positivity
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
      exact hx (mem_filter.mpr ⟨hr,(cost r hr j h₁ v h₂ hz).2.1⟩)
    rw [heq]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _r ∈ G, B)
    · apply sum_le_sum
      intro r hr
      by_cases h : w r j v = 0
      · simpa [h] using hb
      exact (cost r (mem_filter.mp hr).1 j h₁ v h₂ h).2.2
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (MX51.r_shared f hs (ha j h₁) (ha v h₂) he R) hb
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _j ∈ S, 2*J H i*(2*T H*B))
  · apply sum_le_sum
    intro j h₁
    rw [sum_comm]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (pair j h₁)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hj (by positivity)
  rw [sum_const,nsmul_eq_mul,volume52]
  apply (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 2*J H i*(2*T H*B))).trans
  exact le_of_eq (by ring)

def specCap (H i d : ℕ) := 2*(volume52 H i*specRow H i d)
theorem spectral (f : Frame H i d) (hi : i ∈ indices H) (hs : Divs H) (hu : LogRoom H)
    (hsav : Save H i d) (hx : H ≤ X) (hX : X < 2*H)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (D : ℕ) :
    |2*(∑ r ∈ (records (cover H i hw X κ hq d) (radius H i d D)).image Rec.r,
        ∑ j ∈ shortAxis (cell H i hw X κ), ∑ v ∈ shortAxis (cell H i hw X κ),
        specOnly H i X d D (bOf H i d) r j v)| ≤ specCap H i d := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply project f hs _ (X:=X) (fun _ h => axis h) (j_count H i hw X κ) _ _ (spec_nonneg ..)
  intro r hr j _ v _
  obtain ⟨x,he,rfl⟩ := mem_image.mp hr
  exact MX52A.support f hi hu hsav hx hX (rec_info he).2.1 D j v
end MX52A
