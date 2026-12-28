import Prime31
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

open scoped Topology
theorem xi31_price {L : ℕ → ℝ} {M d : ℕ} {ε K : ℝ} (tk : Tau31 ε K)
    (sf : Squarefree M) (g : Good31 M L) (hd : d ∈ M.divisors) :
    |xi31 L M d| ≤ price K ε M * ((M:ℝ)/d)^(7/64-1/2:ℝ) := by
  have hM := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  have h := Nat.dvd_of_mem_divisors hd
  have sub := Nat.primeFactors_mono (Nat.div_dvd_of_dvd h) hM.ne'
  have a : |∏ p ∈ M.primeFactors, normal31 (corr31 L p)| ≤ (M.divisors.card:ℝ)^4 := by
    rw [Finset.abs_prod]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (primes_tau hM) 4)
    rw [← Finset.prod_pow]
    refine prod_le_prod (fun _ _ => abs_nonneg _) ?_
    intro p hp
    obtain ⟨_,ht,hu,_⟩ := normal31_bound (gap31 g hp).1
    rw [abs_of_pos ht];norm_num;exact hu
  have b : |∏ p ∈ (M/d).primeFactors, -corr31 L p| ≤
      M.divisors.card * ((M:ℝ)/d)^(7/64-1/2:ℝ) := by
    rw [Finset.abs_prod]
    apply le_trans (b:=∏ p ∈ (M/d).primeFactors, 2*(p:ℝ)^(7/64-1/2:ℝ))
    · refine prod_le_prod (fun _ _ => abs_nonneg _) ?_
      intro p hp;rw [abs_neg];exact (gap31 g (sub hp)).2
    rw [prod_mul_distrib,Real.finsetProd_rpow _ _ (by intros;positivity),← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree (sf.squarefree_of_dvd (Nat.div_dvd_of_dvd h)),
      Nat.cast_div h (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne' : (d:ℝ) ≠ 0)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans _ (primes_tau hM)
    rw [prod_const,prod_const]
    exact pow_le_pow_right₀ (by norm_num) (Finset.card_le_card sub)
  rw [xi31,abs_mul]
  apply (mul_le_mul a b (abs_nonneg _) (by positivity)).trans
  rw [← mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_right (tk M hM) (by positivity)

def localRow31 (b : ℝ) (i a : Bool) :=
  if i then (if a then normal31 b else -b*normal31 b) else (if a then (0:ℝ) else 1)
def localGram31 (b : ℝ) (i j : Bool) :=
  ∑ a : Bool, ∑ c : Bool, localRow31 b i a * localRow31 b j c * (if a=c then 1 else b)

theorem local_ortho31 {b : ℝ} (h : |b| ≤ 97/98) (i j : Bool) :
    localGram31 b i j = if i=j then 1 else 0 := by
  have e := (normal31_bound h).2.2.2
  cases i <;> cases j <;> simp [localGram31,localRow31] <;>
    first | ring1 | linear_combination e

theorem tensor_ortho31 {L : ℕ → ℝ} {M : ℕ} (h : Good31 M L) (i j : ℕ → Bool) :
    (∏ p ∈ M.primeFactors, localGram31 (corr31 L p) (i p) (j p)) =
      if ∀ p ∈ M.primeFactors, i p = j p then 1 else 0 := by
  split
  · rename_i e
    apply prod_eq_one
    intro p hp;rw [local_ortho31 (gap31 h hp).1,if_pos (e p hp)]
  · rename_i e
    push Not at e
    obtain ⟨p,hp,hn⟩ := e
    exact prod_eq_zero hp (by rw [local_ortho31 (gap31 h hp).1,if_neg hn])

theorem xi31_rows {M d : ℕ} (sf : Squarefree M) (hd : d ∈ M.divisors) (L : ℕ → ℝ) :
    (∏ p ∈ M.primeFactors, localRow31 (corr31 L p) true (decide (p ∣ d))) = xi31 L M d := by
  have dv := Nat.dvd_of_mem_divisors hd
  have hm := (Nat.mem_divisors.mp hd).2
  have hm' := Nat.mul_div_cancel' dv
  have hc := Nat.coprime_of_squarefree_mul (by rwa [hm'] : Squarefree (d*(M/d)))
  have e : M.primeFactors.filter (fun p => ¬p ∣ d) = (M/d).primeFactors := by
    ext p
    rw [mem_filter]
    constructor
    · rintro ⟨hp,hn⟩
      have pr := Nat.prime_of_mem_primeFactors hp
      have he := pr.dvd_mul.mp (show p ∣ d*(M/d) by rw [hm'];exact Nat.dvd_of_mem_primeFactors hp)
      exact Nat.mem_primeFactors.mpr ⟨pr,he.resolve_left hn,right_ne_zero_of_mul (by rwa [hm'] : d*(M/d) ≠ 0)⟩
    · intro hp
      refine ⟨Nat.primeFactors_mono (Nat.div_dvd_of_dvd dv) hm hp,fun he => ?_⟩
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hc.gcd_eq_one ▸ Nat.dvd_gcd he (Nat.dvd_of_mem_primeFactors hp))
  rw [xi31,← e,prod_filter,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  by_cases h : p ∣ d <;> simp [localRow31,h,mul_comm]
end Spec

end Estimate
end MX19
