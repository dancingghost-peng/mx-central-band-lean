import Pay75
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

open MX73 (goodV table)
theorem band_pos (h : MX53.Room H) (g : Band H l u R Z B) : 0 < R := by
  have hp := h.pos
  have hh := lt_of_lt_of_le (by positivity : 0 < 2*logScale H^64) g.start
  exact_mod_cast hh

theorem direct (h : MX53.Room H) (g : Band H l u R Z B) (hl : 0 < l)
    (hs : Q ⊆ goodV X l u R Z) (t : ℕ) :
    ∑ q ∈ Q, table H X t B q ≤ MX73.price H X t B l u R Z := by
  apply le_trans _ (MX73.from_smaller H X t B (band_pos h g) l u Z)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => MX73.nt ..)
  intro q hq
  have he := MX73.unpeel hl (band_pos h g) (hs hq)
    (by decide : 0 < 1) (le_refl 1) (Nat.coprime_one_right X)
    (fun _ _ hp => hp.not_dvd_one)
  simpa using he

theorem signed (H X t q : ℕ) (B : ℝ) :
    |MX72.signed H X t q (centralTags H B)| ≤ 1/4 * table H X t B q := by
  rw [MX72.signed,table,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro e _
  rw [MX72.unitSum,abs_mul,abs_div,abs_neg,abs_one,abs_of_pos (by norm_num : (0:ℝ)<4),D]

end MX75
