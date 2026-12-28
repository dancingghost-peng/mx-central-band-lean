import Bins75
open Finset Filter
noncomputable section
namespace MX75
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags)
open MX73 (allowed primes liftD changes old price)
open MX74 (floorSide gap chargeTag Sieve)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t : ℕ} {P : Finset ℕ} {B : ℝ}

open MX54 (Ch prim LS)
open MX55 (barrier size)
open MX72 (keep D)
open MX48 (Ax)
variable {a b : ℕ → ℂ} {v q Y j : ℕ} {e : Ax} {Q : Finset ℕ}

variable {f g : (s : ℕ) → Ch s → ℂ}
open MX74 (I J m0 n0 number_zero step_mass weight period lowerWave upperWave)
open MX73.Shift (E)
variable {A C : Finset Two}

theorem log_divisors {n : ℕ} (hn : 0 < n) (hp : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, if p ∣ n then log p else 0) ≤ log n := by
  rw [←sum_filter]
  have he : P.filter (fun p => p ∣ n) ⊆ n.primeFactors :=
    fun p h => Nat.mem_primeFactors.mpr ⟨hp p (mem_filter.mp h).1,(mem_filter.mp h).2,hn.ne'⟩
  have hd : (∏ p ∈ P.filter (fun p => p ∣ n), p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun i => i) he).trans (Nat.prod_primeFactors_dvd n)
  rw [←Real.log_prod (f:=fun i : ℕ => (i:ℝ)) (fun p h => by
    exact_mod_cast (hp p (mem_filter.mp h).1).ne_zero),←Nat.cast_prod]
  exact log_le_log (by exact_mod_cast Nat.pos_of_dvd_of_pos hd hn)
    (Nat.cast_le.mpr (Nat.le_of_dvd hn hd))

theorem log_weight (hy : 0 < Y) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ Y) :
    (∑ p ∈ P, log p/p) ≤ 2*log Y := by
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hy : (0:ℝ) < Y)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, 2*((↑(Y/p:ℕ):ℝ)*log p) := by
      apply sum_le_sum
      intro p h
      obtain ⟨pp,pu⟩ := hp p h
      have hn := pp.pos
      have hk : Y/p ≠ 0 := (Nat.div_pos pu hn).ne'
      have hf := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self (Y/p))
      have hh : (Y:ℝ) ≤ 2*(↑(Y/p:ℕ):ℝ)*p := by
        exact_mod_cast hf.le.trans (Nat.mul_le_mul_right p (show Y/p+1 ≤ 2*(Y/p) by omega))
      have hl := log_nonneg (by exact_mod_cast pp.one_lt.le : (1:ℝ) ≤ p)
      apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ log p/p)).trans
      exact le_of_eq (by field_simp)
    _ = 2*∑ j ∈ range Y, ∑ p ∈ P, if p ∣ j+1 then log p else 0 := by
      rw [←mul_sum,sum_comm (s:=range Y)]
      simp only [←sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
    _ ≤ 2*∑ _j ∈ range Y, log Y := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro j hj
      exact (log_divisors (Nat.succ_pos j) (fun p h => (hp p h).1)).trans
        (log_le_log (by positivity) (Nat.cast_le.mpr (mem_range.mp hj)))
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range];ring

end MX75
