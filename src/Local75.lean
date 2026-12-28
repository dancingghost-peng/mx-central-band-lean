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

open MX63.Central (localDen)
variable {p : ℕ}
theorem den (h : p.Prime) (v : ℕ) :
    1 ≤ (localDen v p:ℝ) ∧ (p:ℝ)-1 ≤ localDen v p ∧ (localDen v p:ℝ) ≤ p := by
  have hm := h.two_le
  refine ⟨by exact_mod_cast (show 1 ≤ localDen v p by unfold localDen;split <;> omega),?_,
    by exact_mod_cast (show localDen v p ≤ p by unfold localDen;split <;> omega)⟩
  rw [sub_le_iff_le_add]
  exact_mod_cast (show p ≤ localDen v p + 1 by unfold localDen;split <;> omega)

theorem negative (h : p.Prime) (v : ℕ) :
    0 ≤ 1+(-1:ℝ)/localDen v p ∧ 1+(-1:ℝ)/localDen v p ≤ (factor p)⁻¹ := by
  obtain ⟨hl,_,hu⟩ := den h v
  have hd := zero_lt_one.trans_le hl
  rw [neg_div,←sub_eq_add_neg,factor,inv_inv]
  exact ⟨sub_nonneg.mpr ((div_le_one hd).mpr hl),
    sub_le_sub_left (one_div_le_one_div_of_le hd hu) _⟩

theorem positive (h : p.Prime) (v : ℕ) : 1+(2:ℝ)/localDen v p ≤ (factor p)^2 := by
  have hp : (1:ℝ) < p := by exact_mod_cast h.one_lt
  have hh := sub_pos.mpr hp
  apply (add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    hh (den h v).2.1) 1).trans
  have he : factor p = 1+1/((p:ℝ)-1) := by
    have h0 : (0:ℝ) < p := by linarith
    rw [factor,←one_div,div_eq_iff (factor_pos h).ne']
    field_simp;ring
  rw [he]
  linarith only [sq_nonneg (1/((p:ℝ)-1)),show (2:ℝ)/(p-1) = 2*(1/((p:ℝ)-1)) by ring]

theorem pos_stock (Y : ℕ) : 0 < mass Y :=
  prod_pos (fun _p h => fp (Nat.mem_primesBelow.mp h).2)

theorem pos_chosen (X Y W : ℕ) : 0 < ∏ p ∈ chosen X Y W, factor p :=
  prod_pos fun _p h => fp (ip (mem_filter.mp h).1).1

theorem tail (X Y W v : ℕ) :
    MX72.euler (chosen X Y W) v 2 ≤ (v.totient:ℝ)⁻¹ * (mass W)^2 := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (prod_le_prod (fun p _ => by positivity)
    (fun p h => positive (ip (mem_filter.mp h).1).1 v)).trans
  rw [Finset.prod_pow]
  have hs : chosen X Y W ⊆ stock W := fun p h => (mem_sdiff.mp (mem_filter.mp h).1).1
  apply pow_le_pow_left₀ (pos_chosen X Y W).le
  exact prod_le_prod_of_subset_of_one_le hs
    (fun p h => (fp (ip (mem_filter.mp h).1).1).le)
    (fun p h _ => one_factor (Nat.mem_primesBelow.mp h).2)

end MX75
