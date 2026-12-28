import End49
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real


variable {ι α : Type}
theorem prefix_upper (S : Finset ι) (f g : ι → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ t ∈ S, f t ≤ g t + C) :
    (insert 0 (S.image f)).max' (insert_nonempty ..) ≤
      (insert 0 (S.image g)).max' (insert_nonempty ..) + C := by
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with he|ht
  · subst x
    exact le_add_of_le_of_nonneg (le_max' _ _ (mem_insert_self ..)) hc
  obtain ⟨t,hm,rfl⟩ := mem_image.mp ht
  exact (h t hm).trans (add_le_add (le_max' _ _ (mem_insert_of_mem
    (mem_image_of_mem g hm))) le_rfl)

theorem prefix_diff (S : Finset ι) (f g : ι → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ t ∈ S, |f t-g t| ≤ C) :
    |(insert 0 (S.image f)).max' (insert_nonempty ..) -
      (insert 0 (S.image g)).max' (insert_nonempty ..)| ≤ C := by
  have hl := prefix_upper S f g hc fun t ht => by linarith [(abs_le.mp (h t ht)).2]
  have hr := prefix_upper S g f hc fun t ht => by linarith [(abs_le.mp (h t ht)).1]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem max_diff {x y z C : ℝ} (h : |x-y| ≤ C) : |max z x-max z y| ≤ C := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [abs_le,max_def,max_def]
  split_ifs <;> constructor <;> linarith
theorem sum_diff (S : Finset ι) (g h : ι → ℝ) {D E : ℝ} (he : 0 ≤ E)
    (hd : (S.card:ℝ) ≤ D) (hu : ∀ t ∈ S, |g t-h t| ≤ E) :
    |(∑ t ∈ S, g t) - (∑ t ∈ S, h t)| ≤ D*E := by
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hu).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hd he

end MX50
