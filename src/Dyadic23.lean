import Bands23
import Cut23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18


namespace Bands23
variable (a : Bands23)
theorem masked {f : ℤ → ℂ} (n : ℕ) (J : Finset ℤ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i : ℤ, (2:ℝ)^n ≤ |(i:ℝ)| → ‖f i‖ ≤ C*zz i)
    (hj : ∀ i ∉ J, 2*(2:ℝ)^n ≤ |(i:ℝ)|) :
    ‖(∑' i : ℤ, f i) - ∑ i ∈ J, a.mask n i * f i‖ ≤ C * ∑' i : ℤ, zz i := by
  have hf : Summable f := (high_cut J hC (fun i hi => hc i
    (by linarith [hj i hi, show 0 < (2:ℝ)^n by positivity]))).1
  let g := fun i => a.mask n i * f i
  have hz : ∀ i ∉ J, g i = 0 := by
    intro i hi
    unfold g
    rw [(a.mask_le n i).2.2 (hj i hi),zero_mul]
  have hg : Summable g := summable_of_ne_finset_zero hz
  change ‖(∑' i, f i) - ∑ i ∈ J, g i‖ ≤ _
  have eqg : ∑' i, g i = ∑ i ∈ J, g i := tsum_eq_sum hz
  rw [← eqg,← hf.tsum_sub hg,← tsum_mul_left]
  apply (norm_tsum_le_tsum_norm (hf.sub hg).norm).trans
  apply (hf.sub hg).norm.tsum_le_tsum _ (zz_sum.mul_left _)
  intro i
  change ‖f i - a.mask n i * f i‖ ≤ _
  rw [← one_sub_mul,norm_mul]
  by_cases h : |(i:ℝ)| ≤ (2:ℝ)^n
  · rw [(a.mask_le n i).2.1 h,sub_self,norm_zero,zero_mul]
    unfold zz
    positivity
  · exact (mul_le_of_le_one_left (norm_nonneg _) (a.mask_le n i).1).trans
      (hc i (le_of_not_ge h))

def shells (S : Finset ℕ) (m : ℕ) :=
  S.filter fun l : ℕ => (2:ℝ)^m/2 < l ∧ (l:ℝ) < 2*2^m
def sides (S : Finset ℕ) : Finset ℤ :=
  insert 0 ((S.image fun l : ℕ => (l:ℤ)) ∪ (S.image fun l : ℕ => -(l:ℤ)))

theorem split_mask (n : ℕ) (S : Finset ℕ) (hs : ∀ l ∈ S, 0 < l) (f : ℤ → ℂ) :
    (∑ i ∈ sides S, a.mask n i * f i) = f 0 +
      ∑ m ∈ Finset.range (n+1), ∑ l ∈ shells S m,
        a.band.read (l/(2:ℝ)^m) * (f l + f (-(l:ℤ))) := by
  have hd : Disjoint (S.image fun l : ℕ => (l:ℤ)) (S.image fun l : ℕ => -(l:ℤ)) := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    obtain ⟨k,_,hk⟩ := mem_image.mp hi'
    have := hs l hl
    omega
  have hn : (0:ℤ) ∉ (S.image fun l : ℕ => (l:ℤ)) ∪ (S.image fun l : ℕ => -(l:ℤ)) := by
    intro h
    rcases mem_union.mp h with he|he <;> obtain ⟨l,hl,e⟩ := mem_image.mp he <;>
      have := hs _ hl <;> omega
  rw [sides,sum_insert hn,sum_union hd,sum_image (by intros a _ b _ e; simpa using e),
    sum_image (by intros a _ b _ e; simpa using e),← sum_add_distrib,
    show a.mask n 0 = 1 by simp [mask],one_mul]
  congr 1
  simp only [shells,sum_filter]
  rw [sum_comm (s:=Finset.range (n+1))]
  apply sum_congr rfl
  intro l hl
  have hp := hs l hl
  simp only [mask,if_neg (show (l:ℤ) ≠ 0 by omega), if_neg (show -(l:ℤ) ≠ 0 by omega),
    Int.natAbs_neg,Int.natAbs_natCast,sum_mul,← sum_add_distrib,← mul_add]
  apply sum_congr rfl
  intro m _
  split
  · rfl
  · rename_i h
    rw [show a.band.read (l/(2:ℝ)^m) = 0 from
      Classical.byContradiction fun he => h (a.support _ hp _ he),zero_mul]
end Bands23
end MX19
