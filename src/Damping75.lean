import Mathlib.NumberTheory.EulerProduct.Basic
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

variable {s : ℝ} {p : ℕ}
def damp (s : ℝ) (n : ℕ) := exp (-s * log n)
def rho (s : ℝ) : ℕ →* ℝ where
  toFun n := damp s n / n
  map_one' := by simp [damp]
  map_mul' := by
    intro m n
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    unfold damp
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),mul_add,Real.exp_add,
      div_mul_div_comm]

theorem rho_nn (s : ℝ) (n : ℕ) : 0 ≤ rho s n := by
  change 0 ≤ exp _ / (n:ℝ)
  positivity

theorem rho_lt (hs : 0 ≤ s) (hp : p.Prime) : ‖rho s p‖ < 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (rho_nn ..)]
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hl := log_nonneg hp'.le
  change exp (-s*log p) / p < 1
  rw [div_lt_one (by linarith)]
  exact lt_of_le_of_lt (exp_le_one_iff.mpr (by nlinarith)) hp'

theorem sum_rho (hs : 0 ≤ s) (N : ℕ) :
    HasSum (fun n : (N+1).smoothNumbers => rho s n)
      (∏ p ∈ (N+1).primesBelow, (1 - rho s p)⁻¹) :=
  (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f:=rho s) (fun {_} hp => rho_lt hs hp) (N+1)).2

theorem one_step (hs : 0 < s) (n : ℕ) (hn : 0 < n) :
    rho s (n+1) ≤ (damp s n - damp s (n+1))/s := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm : 0 < (↑(n+1:ℕ):ℝ) := by positivity
  have he := log_le_sub_one_of_pos (div_pos hp hm)
  rw [log_div hp.ne' hm.ne'] at he
  have hv : 1/(↑(n+1:ℕ):ℝ) ≤ log (↑(n+1:ℕ):ℝ) - log n := by
    have hq : (n:ℝ)/(↑(n+1:ℕ):ℝ)+1/(↑(n+1:ℕ):ℝ) = 1 := by
      rw [←add_div,←Nat.cast_succ,div_self hm.ne']
    linarith
  have hf := Real.add_one_le_exp (s*(log (↑(n+1:ℕ):ℝ) - log n))
  have hi := mul_le_mul_of_nonneg_left ((add_le_add_left
    (mul_le_mul_of_nonneg_left hv hs.le) 1).trans hf) (Real.exp_pos (-s*log (↑(n+1:ℕ):ℝ))).le
  rw [←Real.exp_add,show -s*log (↑(n+1:ℕ):ℝ)+s*(log (↑(n+1:ℕ):ℝ)-log n) = -s*log n by ring] at hi
  change exp (-s*log (↑(n+1:ℕ):ℝ))/(↑(n+1:ℕ):ℝ) ≤ _
  rw [le_div_iff₀ hs]
  unfold damp
  rw [mul_add,mul_one] at hi
  rw [div_eq_mul_inv] at *
  linarith only [hi]

end MX75
