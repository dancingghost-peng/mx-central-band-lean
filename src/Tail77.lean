import Rankin77
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

open MX75 (mass rho rho_nn upper_mass)
open MX76 (smooth fl bigfl smallfl largefl exceed grow76 environs slack76)
variable {σ : ℝ}
def farSum (Y N D : ℕ) :=
  ∑ n ∈ (smooth Y N).filter (fun n => D < n), (1:ℝ)/n
theorem rankin_tail (hs : 0 ≤ σ) (ht : σ < 1) (hy : σ*log Y ≤ 1/4)
    (N : ℕ) (hd : 0 < d) : exp (σ*log d) * farSum Y N d ≤ (mass Y)^2 := by
  rw [farSum,mul_sum]
  apply le_trans _ (tilted_sum hs ht hy N)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun n : ℕ => d<n) (smooth Y N)) (fun n _ _ => rho_nn (-σ) n))
  apply sum_le_sum
  intro n hn
  change _ ≤ exp (- -σ*log n)/n
  rw [neg_neg,mul_one_div]
  exact div_le_div_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (Nat.cast_le.mpr (mem_filter.mp hn).2.le)) hs)) (by positivity)
def lower : ℝ := 1/1000000000
def upper : ℝ := 1/200000000
def y0 (H : ℕ) := fl (logScale H^lower)
def d0 (H : ℕ) := fl (logScale H^upper)
theorem gap_tail (A : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ N, farSum (y0 H) N (d0 H) ≤
    logScale H^(-A) := by
  filter_upwards [environs 0,
    ((tendsto_rpow_atTop (by norm_num [lower] : 0<lower)).comp grow76).eventually
      (eventually_ge_atTop 2),
    grow76.eventually (exceed (by norm_num [upper,lower] : 0 < upper-lower) (8*(A+2)))]
    with H e hv he
  intro N
  let L := logScale H
  let V := L ^ lower
  let T := L ^ upper
  have hp : 0 < L := e.room.pos
  change 2 ≤ V at hv
  have hV : 0<V := by linarith
  have hT : 2 ≤ T := hv.trans (Real.rpow_le_rpow_of_exponent_le e.room.oneL
    (by norm_num [upper,lower]))
  have hy : 1 < y0 H := (bigfl hv).1
  have hd : 1 < d0 H := (bigfl hT).1
  have hh : log (y0 H) ≤ V := by
    simpa using log_le_log (by positivity : (0:ℝ)<y0 H) (smallfl V)
  have hi : T - 1 ≤ log (d0 H) := by
    simpa [d0,T,L] using log_le_log (exp_pos (T-1)) (largefl (by linarith : 0 ≤ T))
  let σ := 1/(4*V)
  have hs : 0 < σ := by unfold σ;positivity
  have ht : σ < 1 := (div_lt_one (by linarith : 0<4*V)).mpr (by linarith)
  have hr : σ*log (y0 H) ≤ 1/4 := by
    unfold σ
    field_simp
    linarith
  have hx := rankin_tail hs.le ht hr N (show 0<d0 H by omega)
  have hm : mass (y0 H) ≤ L := by
    apply (upper_mass hy).trans
    have hh' := ((e.factor (by norm_num [lower] : 0≤lower)).relax rfl
      (by norm_num [lower,slack76] : lower+2*slack76 ≤ 1)).le
    rw [Real.rpow_zero,one_mul,Real.rpow_one] at hh'
    exact hh'
  have hg : (A+2)*log L ≤ σ*log (d0 H) := by
    change 8*(A+2)*log L ≤ L^(upper-lower) at he
    rw [Real.rpow_sub hp] at he
    change 8*(A+2)*log L ≤ T/V at he
    rw [le_div_iff₀ hV] at he
    unfold σ
    field_simp
    linarith
  apply le_of_mul_le_mul_left _ (exp_pos (σ*log (d0 H)))
  apply hx.trans
  have hm0 : 0 ≤ mass (y0 H) := by
    unfold mass MX75.factor
    apply prod_nonneg
    intro p h
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesBelow.mp h).2.one_le
    exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ)<p)).mpr h1))
  apply (pow_le_pow_left₀ hm0 hm 2).trans
  change L^2 ≤ _ * L^(-A)
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp,
    ←exp_add,exp_le_exp]
  push_cast
  linarith

end MX77
