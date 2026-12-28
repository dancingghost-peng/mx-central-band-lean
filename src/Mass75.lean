import Shell75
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

theorem small_bins (h : MX53.Room H) : ((bins H).card:ℝ) ≤ logScale H^2 :=
  (number h).trans (by rw [sq];exact mul_le_mul_of_nonneg_right h.base h.pos.le)

theorem column (ls : LS) (h : MX53.Room H) (ha : ∀ n, ‖a n‖ ≤ MX53.B)
    (hY : (Y:ℝ)*logScale H^128 ≤ M) (hu : Y ≤ H) (v : ℕ) :
    (∑ d ∈ levels H Y, packet a M v d/d) ≤ 6*MX53.B^2*(M:ℝ)^2/logScale H^98 := by
  have hl := h.pos
  have hf (d : ℕ) (hd : d ∈ levels H Y) : Nat.log 2 d ∈ bins H :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      ((mem_Icc.mp (mem_filter.mp hd).1).2.trans hu)))
  rw [←sum_fiberwise_of_maps_to hf]
  apply (sum_le_sum fun j _ => one_shell ls h ha hY v j).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (small_bins h) (by positivity)).trans_eq
    (by field_simp)

def rate (H : ℕ) := 24*MX53.B^2/logScale H^96
theorem rate_nn (H : ℕ) : 0 ≤ rate H := by unfold rate;positivity

theorem total (ls : LS) (h : MX53.Room H) (ha : ∀ n, ‖a n‖ ≤ MX53.B)
    (hY : (Y:ℝ)*logScale H^128 ≤ M) (hu : Y ≤ H) (hs : Q ⊆ Icc 1 Y) :
    ∑ q ∈ Q, energy a H M q ≤ rate H * (M:ℝ)^2 := by
  have hl := h.pos
  apply (regroup a M H hs).trans
  apply (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (column ls h ha hY hu v)
    (by positivity : 0 ≤ 1/(v.totient:ℝ))).trans
  rw [←sum_mul]
  have ht : (∑ v ∈ Icc 1 Y, 1/(v.totient:ℝ)) ≤ (2*logScale H)^2 := by
    apply (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hu)
      (fun _ _ _ => by positivity)).trans
    apply (MX54.totients H).trans
    exact pow_le_pow_left₀ (by linarith [h.one]) (by linarith [h.oneL,h.lo]) _
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq
    (by unfold rate;field_simp;ring)

end MX75
