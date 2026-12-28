import Core79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

theorem diag_price (w : Window H X M N P Q) (hm : m ∈ Icc 1 M) :
    diag X m P Q ≤ 16 * cap X N m P := by
  have he := ell_one X
  apply le_trans (b:=∑ p ∈ P, (2 * tau (X-m*p)^3 + 8*(ell X)^5))
  · apply sum_le_sum
    intro p hp
    have hn := w.point hm hp
    have hd := MX73.tau_one (Nat.sub_pos_of_lt (mem_Ico.mp hn).2)
    apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (MX77.unitprice hn w.qs) 2).trans
    apply (two_sq _ _).trans
    change 2*tau (X-m*p)^2 + 2*(2*ell X^2)^2 ≤ _
    have ha := pow_le_pow_right₀ hd (by decide : 2 ≤ 3)
    have hb := pow_le_pow_right₀ he (by decide : 4 ≤ 5)
    linarith
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,cap]
  have hi : 0 ≤ ∑ p ∈ P, tau (X-m*p)^3 := sum_nonneg (fun _ _ => pow_nonneg (tn _) _)
  linarith [mul_le_mul_of_nonneg_right w.num (by positivity : 0 ≤ ell X ^5)]

end MX79

