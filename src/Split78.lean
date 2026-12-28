import Unit78
open Finset Filter
noncomputable section
namespace MX78
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
variable {H d X M N k j D p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX77 (m0 n0 J bigAt colsAt freeCost y0 d0 breadth admissible)
open MX48 (cut rough)
variable {A : Finset Four} {a b : Four}

def trueV (H X v : ℕ) : ℝ := if rough (cut H) v ∧ v.Coprime X then 1 else 0
def slice (H X v : ℕ) : ℝ :=
  if y0 H < v.minFac ∧ (v.minFac:ℝ) ≤ cut H ∧ v.Coprime X then 1 else 0

theorem cut_ge : ∀ᶠ H : ℕ in atTop, (y0 H:ℝ) ≤ cut H := by
  filter_upwards [MX53.room53,MX76.grow76.eventually
    (MX76.powergap (by norm_num [MX77.lower] : MX77.lower < 1) 20)] with H h hc
  have hh : 0 < (H:ℝ) := by exact_mod_cast (show 0<H by have := h.big;omega)
  apply (MX76.smallfl _).trans
  rw [cut,Real.rpow_def_of_pos hh,exp_le_exp]
  rw [Real.rpow_one] at hc
  have hi : logScale H = log 2 + log H := log_mul (by norm_num) hh.ne'
  linarith [h.large,log_two_lt_d9]

theorem rough_test (hv : 1<v) (z : ℝ) : rough z v ↔ z < v.minFac := by
  constructor
  · intro h
    exact h _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hv.ne',Nat.minFac_dvd _,
      (by omega : v≠0)⟩)
  intro h p hp
  exact h.trans_le (Nat.cast_le.mpr (Nat.minFac_le_of_dvd
    (Nat.prime_of_mem_primeFactors hp).two_le (Nat.dvd_of_mem_primeFactors hp)))

theorem classify (hc : (y0 H:ℝ) ≤ cut H) (hv : 1<v) (X : ℕ) :
    unit (y0 H) X v = trueV H X v + slice H X v := by
  rw [unit,trueV,slice,rough_test hv,rough_test hv,Nat.cast_lt]
  by_cases hx : v.Coprime X
  · by_cases ha : (v.minFac:ℝ) ≤ cut H
    · simp [hx,ha,not_lt.mpr ha]
    have hi := hc.trans_lt (lt_of_not_ge ha)
    simp [hx,ha,lt_of_not_ge ha,Nat.cast_lt.mp hi]
  simp [hx]

theorem y_grows (R : ℝ) : ∀ᶠ H : ℕ in atTop, logScale H^R ≤ (y0 H:ℝ) := by
  filter_upwards [MX53.room53,MX76.grow76.eventually (MX76.exceed
    (by norm_num [MX77.lower] : 0 < MX77.lower) (R+1)),
    (tendsto_log_atTop.comp MX76.grow76).eventually (eventually_ge_atTop 1)] with H h he hi
  have hp := h.pos
  change 1 ≤ log (logScale H) at hi
  apply le_trans _ (MX76.largefl (by positivity : 0 ≤ logScale H^MX77.lower))
  rw [Real.rpow_def_of_pos hp R,exp_le_exp]
  linarith
end MX78
