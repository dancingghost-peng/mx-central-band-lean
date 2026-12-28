import Unit76
import Holder76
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

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

def absolute (H X t : ℕ) (B : ℝ) (Q : Finset ℕ) :=
  ∑ q ∈ Q, |MX72.signed H X t q (centralTags H B)|

theorem single_residue (hn : n ≤ X) (q : ℕ) :
    |residue X q n| ≤ (if q ∣ X-n then (1:ℝ) else 0) + 1/(q.totient:ℝ) := by
  have he : n % q = X % q ↔ q ∣ X-n := Nat.modEq_iff_dvd' hn
  rw [residue,if_congr he rfl rfl]
  apply (abs_sub ..).trans
  apply add_le_add
  · split <;> simp
  split <;> simp

theorem read_sum (Q : Finset ℕ) (m : ℕ) :
    (∑ q ∈ Q, if q ∣ m then (1:ℝ) else 0) = ((reads Q m).card:ℝ) := by
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,reads]

theorem raw_rows (ht : t < X) (H : ℕ) (B : ℝ) (Q : Finset ℕ) :
    absolute H X t B Q ≤ 1/4 * (bill (pool H X t B) X Q +
      ((pool H X t B).card:ℝ) * (∑ q ∈ Q, 1/(q.totient:ℝ))) := by
  have he (q : ℕ) : MX72.signed H X t q (centralTags H B) =
      -(1:ℝ)/4 * ∑ x ∈ pool H X t B, residue X q x.prod := by
    rw [pool_sum,MX72.signed,mul_sum]
    rfl
  simp only [absolute,he,abs_mul,abs_div,abs_neg,abs_one,
    abs_of_pos (by norm_num : (0:ℝ)<4),←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sum_le_sum fun q _ => (abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun x h => single_residue ((pool_mem h).2.1.trans ht.le) q)).trans
  rw [sum_comm]
  simp only [sum_add_distrib,read_sum,sum_const,nsmul_eq_mul,bill]
  exact le_rfl

end MX76
