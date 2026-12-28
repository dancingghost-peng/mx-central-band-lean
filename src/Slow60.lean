import Growth60
import Divisor25
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

def dust : ℝ := 1/1000000000
structure Slow (H : ℕ) : Prop where
  large : Large H
  tiny : 6 ≤ speed H
  divisor : ∀ n : ℕ, n ≤ H^16 → (n.divisors.card:ℝ) ≤ speed H
  logs : ((Nat.log 2 (H^16)+1:ℕ):ℝ) ≤ speed H

theorem slow : ∀ᶠ H : ℕ in atTop, Slow H := by
  filter_upwards [large,small_divisors (by unfold dust;norm_num : 0<dust) 16,
    grow (by unfold dust;norm_num : 0<dust) 6 0,
    grow (by unfold dust;norm_num : 0<dust) (16/log 2+1) 1,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with H h hd ht hg hl
  change 1 ≤ Real.log H at hl
  simp only [Real.rpow_zero,pow_zero,mul_one,pow_one] at ht hg
  refine ⟨h,ht,hd,?_⟩
  apply le_trans _ hg
  have hh : (1:ℝ) ≤ H := by linarith [h.big]
  rw [Nat.cast_add,Nat.cast_one,←natFloor_logb_natCast,Nat.cast_pow]
  have hv := Nat.floor_le (logb_nonneg (by norm_num : (1:ℝ) < 2)
    (one_le_pow₀ hh (n:=16)))
  rw [logb_pow] at hv ⊢
  simp only [Real.logb,div_eq_mul_inv] at hv ⊢
  push_cast at *
  linarith

theorem mask_count (R B : ℕ) (hr : 0 < R) :
    2^(primes R B).card ≤ R.divisors.card := by
  apply le_trans (Nat.pow_le_pow_right (by decide : 0<2) (card_filter_le _ _))
  rw [Nat.card_divisors hr.ne',←prod_const]
  apply prod_le_prod' _
  intro p hp
  have h : R.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
    (by rw [Nat.support_factorization];exact hp)
  omega

namespace Slow
variable {H : ℕ} (u : Slow H)
include u

theorem pos : 1 ≤ H := by
  have : (1:ℝ) ≤ H := by linarith [u.large.big]
  exact_mod_cast this

theorem room {m : ℕ} (hm : m ≤ 100) :
    speed H^m ≤ (H:ℝ)^(eps/100) := by
  have h : 1 ≤ (H:ℝ) := by exact_mod_cast u.pos
  unfold speed
  rw [←Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le h
  unfold eps
  linarith [show (m:ℝ) ≤ 100 by exact_mod_cast hm]

theorem small {m : ℕ} (hm : m ≤ 100) : speed H^m ≤ T H := by
  have h : 1 ≤ (H:ℝ) := by exact_mod_cast u.pos
  exact (u.room hm).trans (rpow_le_rpow_of_exponent_le h (by unfold eps;norm_num))

theorem tiny_le {m : ℕ} (hm : m ≤ 100) : speed H^m ≤ H := by
  have h : 1 ≤ (H:ℝ) := by exact_mod_cast u.pos
  exact (u.small hm).trans (by simpa using
    rpow_le_rpow_of_exponent_le h (by unfold eps;norm_num : eps ≤ 1))

theorem dy {n : ℕ} (hn : n ≤ H^16) : ((Nat.log 2 n + 1:ℕ):ℝ) ≤ speed H :=
  (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.log_mono_right hn) 1)).trans u.logs
end Slow

end MX60
