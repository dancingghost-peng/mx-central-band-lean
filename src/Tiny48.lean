import Small48
open Finset
noncomputable section
namespace MX48
open MX MX19
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Filter ArithmeticFunction MX19.Estimate
def points (H : ℕ) (U : ℝ) := Icc 1 ⌊Real.sqrt H⌋₊ ×ˢ Icc 1 ⌊U⌋₊
def powers (H : ℕ) (U : ℝ) := (points H U).image (fun z => z.1^z.2)
variable {H X t n : ℕ} {Q : Finset ℕ} {U : ℝ}
theorem power_hit (hn : n ≤ H) (hp : IsPrimePow n) (hc : ¬ n.Prime)
    (hτ : ∀ m ≤ H^2, (m.divisors.card:ℝ) ≤ U) : n ∈ powers H U := by
  obtain ⟨p,k,hp,hk,rfl⟩ := hp
  have hp' := Nat.prime_iff.mpr hp
  have hk' : 2 ≤ k := by
    have : k ≠ 1 := by intro h; rw [h,pow_one] at hc; exact hc hp'
    omega
  have hb : p^2 ≤ H := (Nat.pow_le_pow_right hp'.pos hk').trans hn
  have he := hτ (p^k) (hn.trans (by nlinarith))
  rw [Nat.divisors_prime_pow hp',card_map,card_range] at he
  apply mem_image.mpr
  refine ⟨(p,k),mem_product.mpr ⟨mem_Icc.mpr ⟨hp'.pos,Nat.le_floor ?_⟩,
    mem_Icc.mpr ⟨hk,Nat.le_floor ?_⟩⟩,rfl⟩
  · exact (Real.le_sqrt_of_sq_le (by exact_mod_cast hb))
  · exact (Nat.cast_le.mpr (Nat.le_succ k)).trans he
theorem power_count (H : ℕ) (hu : 1 ≤ U) :
    ((powers H U).card:ℝ) ≤ Real.sqrt H*U := by
  apply (Nat.cast_le.mpr card_image_le).trans
  simp only [points,card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
  exact mul_le_mul (Nat.floor_le (Real.sqrt_nonneg _)) (Nat.floor_le (by linarith))
    (by positivity) (by positivity)
theorem small_est (s : Support H) (hx : X ≤ H^2) (ht : t < X)
    (hq : Q ⊆ Icc 1 H) (hτ : ∀ m ≤ H^2, (m.divisors.card:ℝ) ≤ U)
    (hu : 1 ≤ U) (hl : Real.log H ≤ U) (hh : 1 ≤ (H:ℝ)) :
    cost s X t Q 1 ≤ Real.sqrt H*(3*U^2) := by
  apply le_trans (thin_cost s 1 hx ht hq hτ hu hl (Icc 1 ⌊Real.sqrt H⌋₊) ?_)
  · rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) (by positivity)
  intro n hn _ q
  by_cases hc : (n:ℝ) ≤ cut H
  · have hm : n ∈ Icc 1 ⌊Real.sqrt H⌋₊ := by
      rw [Real.sqrt_eq_rpow]
      exact mem_Icc.mpr ⟨hn,Nat.le_floor (hc.trans
        (Real.rpow_le_rpow_of_exponent_le hh (by norm_num : (13/100:ℝ) ≤ 1/2)))⟩
    rw [if_pos hm]
    by_cases hp : n.Prime <;> simp [atN,line,small,hc,prime,hp]
  simp only [atN,line,small,if_neg hc,zero_mul,abs_zero]
  split <;> positivity
theorem higher_est (s : Support H) (hx : X ≤ H^2) (ht : t < X) (hh : t ≤ H)
    (hq : Q ⊆ Icc 1 H) (hτ : ∀ m ≤ H^2, (m.divisors.card:ℝ) ≤ U)
    (hu : 1 ≤ U) (hl : Real.log H ≤ U) :
    cost s X t Q 2 ≤ Real.sqrt H*U*(3*U^2) := by
  apply le_trans (thin_cost s 2 hx ht hq hτ hu hl (powers H U) ?_)
  · exact mul_le_mul_of_nonneg_right (power_count H hu) (by positivity)
  intro n hn hnt q
  by_cases hp : IsPrimePow n ∧ ¬ n.Prime
  · have hm := power_hit (hnt.trans hh) hp.1 hp.2 hτ
    have hl' := Real.log_pos (show (1:ℝ) < n by
      exact_mod_cast (show 1 < n by have := hp.1.ne_one; omega))
    have hf : 0 ≤ A (cut H) n ∧ A (cut H) n ≤ Real.log n := by
      change 0 ≤ (if rough (cut H) n then vonMangoldt n else 0) ∧ _ ≤ _
      by_cases he : rough (cut H) n
      · simp [A,keep,he,vonMangoldt_nonneg,vonMangoldt_le_log]
      simp [A,keep,he,hl'.le]
    simp only [atN,line,higher,if_pos hp,if_neg (by decide : (2:ℕ) ≠ 0),if_pos hm,
      abs_mul,abs_neg,abs_of_nonneg (div_nonneg hf.1 hl'.le)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hl').mpr hf.2)
  simp only [atN,line,higher,if_neg hp,neg_zero,zero_mul,abs_zero]
  split <;> positivity
theorem first_three :
    ∀ᶠ H : ℕ in atTop, ∀ X t, H ≤ X → X < 2*H → t ≤ H/2 →
      ∀ s : Support H, ∀ Q ⊆ Icc 1 H,
      cost s X t Q 0 + cost s X t Q 1 + cost s X t Q 2 ≤ 8*(H:ℝ)^(14/25:ℝ) := by
  filter_upwards [small_divisors (by norm_num : (0:ℝ)<1/50) 2,
    slow_log (by norm_num : (0:ℝ)<12) 1 1,eventually_ge_atTop 2] with H hτ hl hh
  intro X t hX hx ht s Q hq
  let U := (H:ℝ)^(1/50:ℝ)
  have hl' : Real.log H ≤ U := by
    simpa only [slack,one_mul,pow_one,show (12:ℝ)/600 = 1/50 by norm_num] using hl
  have hv : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have hu : 1 ≤ U := Real.one_le_rpow hv (by norm_num)
  have hs := Real.one_le_sqrt.mpr hv
  have ha : X ≤ H^2 := by nlinarith
  have hb : t < X := by omega
  apply (add_le_add (add_le_add (unit_bound s X t hq hτ hu hl')
    (small_est s ha hb hq hτ hu hl' hv))
    (higher_est s ha hb (by omega) hq hτ hu hl')).trans
  calc
    _ ≤ 8*(Real.sqrt H*U^3) := by
      have a := mul_le_mul_of_nonneg_right hs (show 0 ≤ U^3 by positivity)
      have b := mul_le_mul_of_nonneg_left hu (show 0 ≤ Real.sqrt H*U^2 by positivity)
      nlinarith only [a,b]
    _ = _ := by
      unfold U
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity)]
      norm_num
end MX48
