import Product44
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.PSeries
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}

open Module Module.End
theorem localTau44 {δ : ℝ} (h : 0 < δ) :
    ∃ (B : ℝ) (t : ℕ), 1 ≤ B ∧ ∀ p : ℕ, p.Prime → ∀ m : ℕ,
      ((m:ℝ)+1)^25 ≤ (if p < t then B else 1) * ((p:ℝ)^m)^δ := by
  let r := (2:ℝ)^δ
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) h
  have rp : 0 < r := by linarith
  obtain ⟨D,hD⟩ := (tendsto_pow_const_div_const_pow_of_one_lt 25 hr).bddAbove_range
  obtain ⟨t,ht⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((2:ℝ)^25)))
  refine ⟨max 1 (D*r),t,le_max_left _ _,?_⟩
  intro p hp m
  have s : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  rw [← Real.rpow_natCast_mul (by positivity),mul_comm (m:ℝ) δ,
    Real.rpow_mul_natCast (by positivity)]
  split
  · have y : ((m:ℝ)+1)^25 / r^(m+1) ≤ D := by
      simpa using (hD (Set.mem_range_self (f:=fun n : ℕ => (n:ℝ)^25 / r^n) (m+1)))
    have l := (div_le_iff₀ (by positivity)).mp y
    rw [pow_succ' r m,← mul_assoc] at l
    exact l.trans (mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ (by linarith : 0 ≤ r) (Real.rpow_le_rpow (by norm_num) s h.le) m)
        (by positivity) (le_trans zero_le_one (le_max_left _ _)))
  · rename_i b
    have a : (m:ℝ)+1 ≤ 2^m := by exact_mod_cast (show m+1 ≤ 2^m from Nat.lt_two_pow_self)
    rw [one_mul]
    exact (pow_le_pow_left₀ (by positivity) a 25).trans
      ((pow_right_comm (2:ℝ) m 25).le.trans
        (pow_le_pow_left₀ (by norm_num) (ht p (le_of_not_gt b)) m))

theorem tau44 {δ : ℝ} (h : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card:ℝ)^25 ≤ C * (n:ℝ)^δ := by
  obtain ⟨B,t,hb,w⟩ := localTau44 h
  have u : 0 < B := by linarith
  refine ⟨B^t,by positivity,?_⟩
  intro n hn
  rw [Nat.card_divisors hn,Nat.cast_prod,← Finset.prod_pow]
  let T := n.primeFactors.filter fun p => p < t
  have e : T ⊆ Finset.range t := fun p hp => Finset.mem_range.mpr (mem_filter.mp hp).2
  have f : (∏ p ∈ n.primeFactors, if p < t then B else 1) ≤ B^t := by
    rw [← Finset.prod_filter,prod_const]
    exact pow_le_pow_right₀ hb ((Finset.card_le_card e).trans_eq (Finset.card_range _))
  have d : (∏ p ∈ n.primeFactors, ((p:ℝ)^(n.factorization p))^δ) = (n:ℝ)^δ := by
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    exact congrArg (fun z : ℝ => z^δ) (by exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ (n:ℝ)^δ))
  rw [← d,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro p hp
  simpa only [Nat.cast_add,Nat.cast_one] using w p (Nat.mem_primeFactors.mp hp).1 (n.factorization p)

end Spec
end Estimate
end MX19
