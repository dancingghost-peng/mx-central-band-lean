import Loss80
import Mom73
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

theorem Dsum (hs : Q ⊆ Icc 1 X) :
    ∑ q ∈ Q, D q ≤ ell X^8 := by
  apply le_trans _ (MX73.third X)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => by have := tn q;positivity))
  apply sum_le_sum
  intro q hq
  have hp : 0<q := (mem_Icc.mp (hs hq)).1
  apply (mul_le_mul_of_nonneg_left (MX73.inverse hp) (tn q)).trans
  rw [←mul_div_assoc,←sq]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (MX73.tau_one hp) (by decide))
    (Nat.cast_nonneg _)

theorem both_sum (Q : Finset ℕ) :
    (∑ q ∈ Q, ∑ d ∈ Q, fee q d) =
      12*Q.card*(∑ q ∈ Q, D q) + 3*(∑ q ∈ Q, D q)^2 := by
  simp only [fee,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_mul]
  ring

theorem fees (hs : Q ⊆ Icc 1 X) {A : ℝ} (ha : 1 ≤ A) (hh : (Q.card:ℝ) ≤ A) :
    (∑ q ∈ Q, ∑ d ∈ Q, fee q d) ≤ 15*A*ell X^16 := by
  rw [both_sum]
  have he := ell_one X
  have hs' := Dsum hs
  have hp : 0 ≤ ∑ q ∈ Q, D q := sum_nonneg fun q _ => Dpos q
  have ht := pow_le_pow_right₀ he (show 8 ≤ 16 by decide)
  apply (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 12))
      (hs'.trans ht) hp (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hs' 2) (by norm_num : (0:ℝ) ≤ 3))).trans
  rw [←pow_mul]
  change 12*A*ell X^16 + 3*ell X^16 ≤ _
  nlinarith [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ ell X^16)]

end MX80

