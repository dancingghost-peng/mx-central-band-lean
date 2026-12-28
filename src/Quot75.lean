import Damping75
import LogPrime75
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

variable {s : ℝ} {p : ℕ}
theorem factor_pos (hp : p.Prime) : 0 < 1 - 1/(p:ℝ) := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)

theorem denominator (hs : 0 ≤ s) (hp : p.Prime) : 0 < 1-rho s p :=
  sub_pos.mpr ((le_abs_self _).trans_lt (by simpa using rho_lt hs hp))

theorem factor_le (hs : 0 ≤ s) (hp : p.Prime) :
    (1 - 1/(p:ℝ))⁻¹ ≤ exp (2*s*(log p/p)) * (1-rho s p)⁻¹ := by
  have h1 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h2 : (0:ℝ) < p := by linarith
  have hl := log_nonneg (by linarith : (1:ℝ) ≤ p)
  have he := Real.add_one_le_exp (-s*log p)
  have h3 : 1-rho s p ≤ 1-1/(p:ℝ)+s*log p/p := by
    change 1-exp (-s*log p)/p ≤ _
    field_simp
    rw [neg_mul] at he
    linarith
  have h4 : 1/2 ≤ 1 - 1/(p:ℝ) := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h1]
  rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ (factor_pos hp) (denominator hs hp),one_mul]
  apply h3.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (factor_pos hp).le)
  have hw := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*s*(log p/p) by positivity)
  simp only [div_eq_mul_inv] at hw ⊢
  linarith only [hw]

theorem ratio (hy : 1 < Y) :
    (∏ p ∈ (Y+1).primesBelow, (1 - 1/(p:ℝ))⁻¹) ≤
     exp 4 * ∏ p ∈ (Y+1).primesBelow, (1-rho (1/log Y) p)⁻¹ := by
  have hp (p : ℕ) (h : p ∈ (Y+1).primesBelow) : p.Prime ∧ p ≤ Y :=
    ⟨(Nat.mem_primesBelow.mp h).2,Nat.le_of_lt_succ (Nat.mem_primesBelow.mp h).1⟩
  have hl := Real.log_pos (by exact_mod_cast hy : (1:ℝ) < Y)
  apply (prod_le_prod (fun p h => (inv_pos.mpr (factor_pos (hp p h).1)).le)
    (fun p h => factor_le (by positivity : 0 ≤ 1/log Y) (hp p h).1)).trans
  rw [prod_mul_distrib,←Real.exp_sum,←mul_sum]
  apply mul_le_mul_of_nonneg_right _
    (prod_nonneg fun p h => (inv_pos.mpr (denominator (by positivity) (hp p h).1)).le)
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left (log_weight (by omega : 0 < Y) hp)
    (by positivity : 0 ≤ 2*(1/log Y))).trans
  exact le_of_eq (by field_simp;ring)

end MX75
