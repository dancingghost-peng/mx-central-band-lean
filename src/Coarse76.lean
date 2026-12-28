import Big76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

def chunks (Z N : ℕ) := (Icc 1 N).filter (coarse Z)
theorem coarse_recip (hz : 0 < Z) (hu : N ≤ (Z+1)^r) :
    ∑ d ∈ chunks Z N, 1/(d:ℝ) ≤ 2* (2:ℝ)^r := by
  by_cases hn : 0 < N
  · have ha : ∑ d ∈ chunks Z N, (↑(N/d:ℕ):ℝ) ≤ N * (2:ℝ)^r := by
      calc
        _ = ∑ d ∈ chunks Z N, ∑ i ∈ range N, if d ∣ i+1 then (1:ℝ) else 0 := by
          simp only [←sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.card_multiples]
        _ = ∑ i ∈ range N, (((chunks Z N).filter (fun d => d ∣ i+1)).card:ℝ) := by
          rw [sum_comm]
          simp only [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
        _ ≤ ∑ _i ∈ range N, (2:ℝ)^r := by
          apply sum_le_sum
          intro i hi
          have hs : (chunks Z N).filter (fun d => d ∣ i+1) ⊆ big Z (i+1) := by
            intro d hd
            obtain ⟨hg,hv⟩ := mem_filter.mp hd
            exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv,(Nat.succ_pos i).ne'⟩,
              (mem_filter.mp hg).2⟩
          exact_mod_cast (card_le_card hs).trans
            (bound_big hz (Nat.succ_pos i) (show i+1 ≤ (Z+1)^r from Nat.le_trans (mem_range.mp hi) hu))
        _ = _ := by simp
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : 0 < (N:ℝ))
    rw [mul_sum]
    apply le_trans (b:=∑ d ∈ chunks Z N, 2*(↑(N/d:ℕ):ℝ))
    · apply sum_le_sum
      intro d hd
      obtain ⟨hp,hq⟩ := mem_Icc.mp (mem_filter.mp hd).1
      have hk : N/d ≠ 0 := (Nat.div_pos hq hp).ne'
      have hf := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (N/d))
      rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
      exact_mod_cast hf.le.trans (Nat.mul_le_mul_right d (show N/d+1 ≤ 2*(N/d) by omega))
    rw [←mul_sum]
    linarith only [ha]
  rw [show N = 0 by omega]
  simp [chunks]

def clearSet (Y Z N : ℕ) := (Icc 1 N).filter (clean Y Z)

theorem clear_recip (Y : ℕ) (hz : 0 < Z) (hu : N ≤ (Z+1)^r) :
    (∑ m ∈ clearSet Y Z N, 1/(m:ℝ)) ≤ mass Y * (2*(2:ℝ)^r) := by
  let S := (smooth Y N) ×ˢ (chunks Z N)
  have hs : clearSet Y Z N ⊆ S.image (fun x => x.1*x.2) := by
    intro m hm
    obtain ⟨hm,ha⟩ := mem_filter.mp hm
    obtain ⟨hp,hb⟩ := mem_Icc.mp hm
    obtain ⟨a,b,h1,h2,rfl⟩ := split hp ha
    have hd : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul (show 0 < a*b from hp).ne')
    have he : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul (show 0 < a*b from hp).ne')
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hd,(Nat.le_mul_of_pos_right _ he).trans hb⟩,h1⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨he,(Nat.le_mul_of_pos_left _ hd).trans hb⟩,h2⟩⟩,rfl⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
  apply (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans
  apply le_trans _ (mul_le_mul (reciprocal Y N) (coarse_recip hz hu)
    (by positivity) (MX75.pos_stock _).le)
  rw [sum_product,sum_mul]
  simp only [mul_sum,Nat.cast_mul,one_div,mul_inv];exact le_rfl

end MX76
