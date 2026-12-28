import Local75
import Removed75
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

open MX63.Central (localDen)
theorem negative_cost (hx : 0 < X) (hy : 1 < Y) (hl : 1 ≤ log Y) (hw : Y ≤ W) (v : ℕ) :
    MX72.euler (chosen X Y W) v (-1) ≤ (v.totient:ℝ)⁻¹ * ratioCost X Y W := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (ratio_cost hx hy hl hw)
  rw [←prod_inv_distrib]
  exact prod_le_prod (fun p h => (negative (ip (mem_filter.mp h).1).1 v).1)
    (fun p h => (negative (ip (mem_filter.mp h).1).1 v).2)

def eCost (X Y W k : ℕ) := ratioCost X Y W + truncCost W k

theorem per_v (hx : 0 < X) (hy : 1 < Y) (hl : 1 ≤ log Y) (hw : Y ≤ W) (v k : ℕ) :
    MX72.euler (chosen X Y W) v (-1) + MX72.euler (chosen X Y W) v 2 / 2^(2*k+1) ≤
    (v.totient:ℝ)⁻¹ * eCost X Y W k := by
  rw [eCost,mul_add,truncCost,←mul_div_assoc]
  refine add_le_add (negative_cost hx hy hl hw v)
    (div_le_div_of_nonneg_right ((tail X Y W v).trans ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pos_stock W).le (upper_mass (hy.trans_le hw)) 2) (by positivity)

theorem main_le (hx : 0 < X) (hy : 1 < Y) (hl : 1 ≤ log Y) (hw : Y ≤ W)
    (H : ℕ) (B : ℝ) (V : Finset ℕ) (k : ℕ) :
    MX73.main H B (chosen X Y W) V k ≤ MX72.C0 H B *
      ((∑ v ∈ V, (v.totient:ℝ)⁻¹)*eCost X Y W k) := by
  unfold MX73.main
  rw [sum_mul]
  apply mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => per_v hx hy hl hw v k)
  have := MX53.bp
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold MX72.C0 MX65.bill
  positivity

end MX75
