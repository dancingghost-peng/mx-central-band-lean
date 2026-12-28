import Gap75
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

theorem low_end (h : MX53.Room H) (hz : 0 < Z)
    (hl : 2*(H:ℝ)^(46/100:ℝ)*Z ≤ l) :
    (H:ℝ)^(46/100:ℝ) ≤ ((l/Z:ℕ):ℝ) := by
  have hp : 1 ≤ (H:ℝ)^(46/100:ℝ) := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ H by have := h.big;omega)) (by norm_num)
  have hf : l < (l/Z+1)*Z := by
    have he := Nat.mod_add_div l Z
    have hs := Nat.mod_lt l hz
    rw [add_mul,one_mul,mul_comm]
    omega
  have h1 : (l:ℝ) < ((↑(l/Z:ℕ):ℝ)+1)*Z := by exact_mod_cast hf
  have h2 := lt_of_mul_lt_mul_right (hl.trans_lt h1) (Nat.cast_nonneg _)
  linarith

theorem high_end (hr : 0 < R) (hu : (u:ℝ)*logScale H^128 ≤ floorSide H B * R) :
    ((u/R:ℕ):ℝ)*logScale H^128 ≤ floorSide H B := by
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hr : 0 < (R:ℝ))
  rw [mul_right_comm]
  have hh : ((u/R:ℕ):ℝ)*R ≤ u := by exact_mod_cast Nat.div_mul_le_self u R
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans hu

theorem band_of (h : MX53.Room H) (hz : 0 < Z) (hu : u ≤ H)
    (hc : (Z:ℝ) ≤ (H:ℝ)^(19/1000:ℝ)) (hr : 2*logScale H ^ 64 ≤ (R:ℝ))
    (hl : 2*(H:ℝ)^(46/100:ℝ)*Z ≤ l)
    (hf : (u:ℝ)*logScale H^128 ≤ floorSide H B * R) : Band H l u R Z B := by
  have hp := h.pos
  have hm : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by have := h.big;omega)
  have hy : (Z:ℝ) ≤ H := hc.trans ((Real.rpow_le_rpow_of_exponent_le hm
    (by norm_num : (19/1000:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hn := (show 0 < 2*logScale H^64 by positivity).trans_le hr
  exact ⟨hu,Nat.cast_le.mp hy,hc,hr,low_end h hz hl,high_end (by exact_mod_cast hn) hf⟩

end MX75
