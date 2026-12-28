import Special24
import Mathlib.NumberTheory.ArithmeticFunction.Misc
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


theorem prime_power_cost (k : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ,
    0 < n → (n.divisors.card:ℝ)^k ≤ B*(n:ℝ) := by
  obtain ⟨b,hb⟩ := (tendsto_pow_const_div_const_pow_of_one_lt k
    (show (1:ℝ)<2 by norm_num)).bddAbove_range
  let C := max 1 (2*b)
  have hc : 1 ≤ C := le_max_left .. 
  refine ⟨C^(2^k:ℕ),one_le_pow₀ hc,?_⟩
  intro n hn
  let e := n.factorization
  have h (p : ℕ) (hp : p ∈ n.primeFactors) :
      (((e p:ℕ):ℝ)+1)^k ≤ (if p < 2^k then C else 1)*(p:ℝ)^(e p) := by
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split
    · have h₁ : (((e p+1:ℕ):ℝ)^k / 2^(e p+1)) ≤ b := hb (Set.mem_range_self (e p+1))
      rw [div_le_iff₀ (by positivity),pow_succ] at h₁
      push_cast at h₁
      apply le_trans (b:=2*b * (2:ℝ)^e p)
      · linarith only [h₁]
      exact mul_le_mul (le_max_right ..) (pow_le_pow_left₀ (by norm_num) hp' _)
        (by positivity) (zero_le_one.trans hc)
    · rename_i he
      rw [one_mul]
      have h₁ : ((e p:ℕ):ℝ)+1 ≤ (2:ℝ)^(e p) := by exact_mod_cast (show e p + 1 ≤ 2 ^ e p from Nat.lt_two_pow_self)
      have h₂ : (2:ℝ)^k ≤ p := by exact_mod_cast le_of_not_gt he
      exact (pow_le_pow_left₀ (by positivity) h₁ k).trans (by
        rw [← pow_mul,mul_comm,pow_mul]; gcongr)
  have hn' : ∏ p ∈ n.primeFactors, (p:ℝ)^e p = (n:ℝ) := by
    have h₁ := Nat.prod_primeFactors_coe_pow_factorization hn.ne'
    rw [← Finset.prod_attach n.primeFactors (fun p => (p:ℝ)^e p)]
    exact_mod_cast h₁.symm
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,← prod_pow]
  simp only [Nat.cast_add,Nat.cast_one]
  apply (prod_le_prod (fun _ _ => by positivity) h).trans
  rw [prod_mul_distrib,hn',← prod_filter,prod_const]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀ hc ((card_le_card
    (show n.primeFactors.filter (· < 2^k) ⊆ range (2^k) from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (le_of_eq (card_range _)))

theorem small_divisors {ε : ℝ} (he : 0 < ε) (d : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ n : ℕ, n ≤ H^d → (n.divisors.card:ℝ) ≤ (H:ℝ)^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (((d:ℝ)+1)/ε)
  have hk' := (div_lt_iff₀ he).mp hk
  have hk₀ : 0 < k := Nat.cast_pos.mp (lt_trans (by positivity) hk)
  obtain ⟨B,_,h⟩ := prime_power_cost k
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop B)] with H hH hB
  intro n hn
  have hu : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  by_cases hp : 0 < n
  · apply le_of_pow_le_pow_left₀ hk₀.ne' (by positivity)
    apply (h n hp).trans
    have hn' : (n:ℝ) ≤ (H:ℝ)^d := by exact_mod_cast hn
    apply (mul_le_mul hB hn' (by positivity) (by positivity)).trans
    rw [← Real.rpow_mul_natCast (by positivity),mul_comm (H:ℝ),← pow_succ,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu (by push_cast; linarith)
  simp only [show n = 0 by omega,Nat.divisors_zero,card_empty,Nat.cast_zero]
  positivity
end Estimate
end MX19
