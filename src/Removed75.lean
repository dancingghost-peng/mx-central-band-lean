import Euler75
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

def ratioCost (X Y W : ℕ) := exp (2*log X / Y) * (exp 4 * (1 + log Y)) / log ((W:ℝ)+1)
def truncCost (W k : ℕ) := (exp 4 * (1 + log W))^2 / 2^(2*k+1)

theorem ratio_cost (hx : 0 < X) (hy : 1 < Y) (hl : 1 ≤ log Y) (hw : Y ≤ W) :
    (∏ p ∈ chosen X Y W, factor p)⁻¹ ≤ ratioCost X Y W := by
  have hp : 0 < (W:ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hh := Real.log_pos (show 1 < (W:ℝ)+1 by linarith)
  have hm : 0 < ∏ p ∈ chosen X Y W, factor p :=
    prod_pos fun p h => fp (ip (mem_filter.mp h).1).1
  have hn : 0 < mass Y := prod_pos fun p h => fp (Nat.mem_primesBelow.mp h).2
  rw [ratioCost,←one_div,div_le_div_iff₀ hm hh,one_mul]
  apply (lower_mass W).trans
  rw [full hw X,mul_assoc,mul_comm (∏ p ∈ chosen X Y W, factor p)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (dropped hx (by omega) hl W) (upper_mass hy) hn.le (by positivity)) hm.le

end MX75
