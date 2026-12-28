import Continuous26
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

namespace Spec

variable {N : ℕ} {K : ℝ} {M : DivAt N}
theorem int_price (M : DivAt N) :
    Integrable (fun u => (1/4:ℝ)^boxJ u) := by
  have h : Integrable (tiles N).shells.price (spectrum N) := (tiles N).shells.full.1
  change Integrable (tiles N).shells.price (atoms N + ∑ m : DivAt N, volume.map (line m)) at h
  rw [integrable_add_measure,integrable_finsetSum_measure] at h
  exact (embLine M).integrable_map_iff.mp (h.2 M (mem_univ _))

def priceEntry (N M m : ℕ) (K : ℝ) :=
  K*N.divisors.card*M.divisors.card*m.divisors.card*
    (Real.sqrt (m.gcd N:ℝ)/Real.sqrt N)
theorem estimate_eis {m : ℕ} (hm : 0 < m) (M : DivAt N)
    (hk : 0 ≤ K) {u : ℝ} {z : ℂ} (hz : ‖z‖ ≤ K/2*(1+|u|)) :
    ‖eisen N M u z m‖ ≤ priceEntry N M m K * 2^boxJ u := by
  have hp := Nat.pos_of_mem_divisors M.property
  have hn := Nat.pos_of_ne_zero (Nat.mem_divisors.mp M.property).2
  apply (eis_point (eisData N M.val hn z (zeta_height hz hk)) hm hp hn
    (Nat.dvd_of_mem_divisors M.property)).trans
  exact le_of_eq (by unfold priceEntry;ring)
theorem high (j : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    A / ((2:ℝ)^j)^204 * 2^j * 2^j ≤ A*(1/4:ℝ)^j := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_assoc,
    div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),
    mul_assoc,← sq,show (4:ℝ)^j = (2^j:ℝ)^2 by rw [← pow_mul,mul_comm,pow_mul];norm_num,
    ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide)) ha

end Spec

end Estimate
end MX19
