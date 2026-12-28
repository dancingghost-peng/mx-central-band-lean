import Transfer76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

theorem harmonic_all (Y k N : ℕ) : harmonic Y k N ≤ mass Y ^ (2^k) := by
  induction k with
  | zero => simpa only [harmonic,pow_zero,pow_one] using reciprocal Y N
  | succ k ih =>
    rw [pow_succ,pow_mul]
    exact (harmonic_step Y k N).trans
      (pow_le_pow_left₀ (by unfold harmonic cnt;positivity) ih 2)

theorem moments (Y k N : ℕ) : moment Y k N ≤ N * mass Y ^ (2^k-1) := by
  induction k generalizing N with
  | zero => simp [moment,Nat.card_Icc]
  | succ k ih =>
    have he : 2^(k+1)-1 = (2^k-1)+2^k := by
      rw [pow_succ]
      have : 0 < 2^k := pow_pos (by decide : 0 < (2:ℕ)) k
      omega
    rw [he,pow_add,←mul_assoc]
    have hp := MX75.pos_stock Y
    apply (moment_step Y k N).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_all Y k N) (by positivity))
    rw [harmonic,mul_sum]
    apply sum_le_sum
    intro d hd
    have hd' : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hq : (↑(N/d:ℕ):ℝ) ≤ (N:ℝ)/d := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self N d
    apply (mul_le_mul_of_nonneg_left ((ih (N/d)).trans
      (mul_le_mul_of_nonneg_right hq (by positivity))) (pow_nonneg (cnt_nn Y d) k)).trans
    exact le_of_eq (by ring)

theorem sixteenth (hy : 1 < Y) (N : ℕ) :
    (∑ m ∈ Icc 1 N, cnt Y m ^ 16) ≤ N * (exp 4 * (1+log Y)) ^ 65535 := by
  apply (moments Y 16 N).trans
  rw [show (2:ℕ)^16-1 = 65535 by decide]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (MX75.pos_stock Y).le (MX75.upper_mass hy) _) (by positivity)

end MX76
