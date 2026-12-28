import Batch74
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

theorem quarter {x L : ℝ} (hl : 1 ≤ L) (hx : x ≤ 1/L^128) :
    √x ≤ 1/L^32 ∧ √(√x) ≤ 1/L^32 := by
  have hl' : 0 < L := by linarith
  have h : √x ≤ 1/L^64 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,one_pow,←pow_mul]
    exact hx
  have h' : √(√x) ≤ 1/L^32 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,one_pow,←pow_mul]
    exact h
  exact ⟨h.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hl (by decide : 32 ≤ 64))),h'⟩

theorem smaller (a : MX53.Room H)
    (hd : (d:ℝ)*logScale H ^ 128 ≤ floorSide H B) :
    (d:ℝ) ≤ floorSide H B ∧ (d:ℝ)/floorSide H B ≤ 1/logScale H^128 := by
  have hf : 0 < floorSide H B := by unfold floorSide;positivity
  have hl := a.pos
  refine ⟨(le_mul_of_one_le_right (by positivity) (one_le_pow₀ a.oneL)).trans hd,
    (div_le_div_iff₀ hf (by positivity)).mpr ?_⟩
  simpa using hd

theorem narrow (a : MX53.Room H)
    (hd : (d:ℝ)*logScale H ^ 128 ≤ floorSide H B) (hr : logScale H ^ 64 ≤ (r:ℝ)) :
    gap H d r B ≤ 3/logScale H ^ 32 := by
  have hl := a.pos
  have hg : √(1/(r:ℝ)) ≤ 1/logScale H ^ 32 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,one_pow,←pow_mul]
    exact one_div_le_one_div_of_le (by positivity) hr
  obtain ⟨hx,hy⟩ := quarter a.oneL (smaller a hd).2
  unfold gap
  exact (add_le_add (add_le_add hg hx) hy).trans_eq (by ring)

structure Band (H l u R Z : ℕ) (B : ℝ) : Prop where
  len : u ≤ H
  small : Z ≤ H
  cutoff : (Z:ℝ) ≤ (H:ℝ)^(19/1000:ℝ)
  start : 2*logScale H ^ 64 ≤ (R:ℝ)
  low : (H:ℝ)^(46/100:ℝ) ≤ ((l/Z:ℕ):ℝ)
  high : ((u/R:ℕ):ℝ)*logScale H ^ 128 ≤ floorSide H B

theorem within (g : Band H l u R Z B) (hd : d ∈ allowed X l u R Z) :
    (H:ℝ)^(46/100:ℝ) ≤ d ∧ d ≤ H ∧ (d:ℝ)*logScale H ^ 128 ≤ floorSide H B := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hd).1
  exact ⟨g.low.trans (Nat.cast_le.mpr h1),h2.trans ((Nat.div_le_self ..).trans g.len),
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2) (by positivity)).trans g.high⟩

end MX75
