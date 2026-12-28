import Harm75
import Quot75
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

variable {p : ℕ}
def stock (n : ℕ) := (n+1).primesBelow
def intervalP (Y W : ℕ) := stock W \ stock Y
def chosen (X Y W : ℕ) := (intervalP Y W).filter fun p => ¬ p ∣ X
def omitted (X Y W : ℕ) := (intervalP Y W).filter fun p => p ∣ X

theorem upper_mass (hy : 1 < Y) : mass Y ≤ exp 4 * (1 + log Y) := by
  have hl := log_pos (by exact_mod_cast hy : (1:ℝ) < Y)
  apply (ratio hy).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [one_div,inv_inv] using damped (by positivity : 0 < 1/log Y) Y

theorem ip (h : p ∈ intervalP Y W) : p.Prime ∧ Y < p ∧ p ≤ W := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h
  obtain ⟨hu,hp⟩ := Nat.mem_primesBelow.mp ha
  have hn : ¬p < Y+1 := fun hh => hb (Nat.mem_primesBelow.mpr ⟨hh,hp⟩)
  exact ⟨hp,by omega,by omega⟩

theorem fp (h : p.Prime) : 0 < factor p := inv_pos.mpr (factor_pos h)

theorem one_factor (h : p.Prime) : 1 ≤ factor p := by
  rw [factor,←one_div]
  exact (one_le_div (factor_pos h)).mpr (sub_le_self _ (by positivity))

theorem fact_est (h : p.Prime) : factor p ≤ exp (2/(p:ℝ)) := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  have hp : 0 < (p:ℝ) := by linarith
  apply le_trans _ (Real.add_one_le_exp _)
  rw [factor,←one_div,div_le_iff₀ (factor_pos h)]
  field_simp
  nlinarith

theorem dropped (hx : 0 < X) (hy : 0 < Y) (hl : 1 ≤ log Y) (W : ℕ) :
    (∏ p ∈ omitted X Y W, factor p) ≤ exp (2*log X / Y) := by
  have hp (p : ℕ) (h : p ∈ omitted X Y W) := (ip (mem_filter.mp h).1).1
  have hu := log_divisors hx hp
  have hsum : (∑ p ∈ omitted X Y W, log p) ≤ log X := by
    exact (sum_congr rfl fun p h => (if_pos (mem_filter.mp h).2).symm).le.trans hu
  apply (prod_le_prod (fun p h => (fp (hp p h)).le) (fun p h => fact_est (hp p h))).trans
  rw [←Real.exp_sum]
  apply Real.exp_le_exp.mpr
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  rw [mul_sum,sum_div]
  apply sum_le_sum
  intro p h
  have hh : (Y:ℝ) ≤ p := Nat.cast_le.mpr (ip (mem_filter.mp h).1).2.1.le
  have hv := hl.trans (log_le_log (by positivity) hh)
  have h1 := (by exact_mod_cast hy : (0:ℝ) < Y).trans_le hh
  rw [div_le_div_iff₀ h1 (by positivity)]
  nlinarith only [hh,mul_le_mul_of_nonneg_right hv h1.le]

theorem full (hy : Y ≤ W) (X : ℕ) :
    mass W = (∏ p ∈ chosen X Y W, factor p)*(∏ p ∈ omitted X Y W, factor p)*mass Y := by
  have hs : stock Y ⊆ stock W := by
    intro p h
    obtain ⟨hl,hp⟩ := Nat.mem_primesBelow.mp h
    exact Nat.mem_primesBelow.mpr ⟨by omega,hp⟩
  have hf := prod_filter_mul_prod_filter_not (intervalP Y W) (fun p => p ∣ X) factor
  rw [chosen,omitted,mul_comm (∏ p ∈ (intervalP Y W).filter (fun p => ¬ p ∣ X), factor p),
    hf,intervalP]
  exact (prod_sdiff hs).symm

end MX75
