import Local80
import Abel80
import Unit80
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

def D (d : ℕ) := tau d * MX79.inv d
def fee (q d : ℕ) := 6*D d + 6*D q + 3*D q*D d

theorem Dpos (q : ℕ) : 0 ≤ D q :=
  mul_nonneg (tn q) (by unfold MX79.inv; positivity)
theorem fee_pos (q d : ℕ) : 0 ≤ fee q d := by
  have := Dpos q
  have := Dpos d
  unfold fee;positivity

theorem loss_pre (hq : 0<q) (hd : 0<d) (hp : p.Coprime q) (hr : r.Coprime d)
    (X t : ℕ) :
    pre t (loss X q d p r) = -(pre t (mixed X p q d) * MX79.inv d) -
      pre t (mixed X r d q) * MX79.inv q - pre t (diffU (q*d)) * MX79.inv q * MX79.inv d := by
  simp only [pre, split_loss hq hd hp hr,sum_sub_distrib,sum_neg_distrib,sum_mul]

theorem loss_zero (hq : 0<q) (hd : 0<d) (hx : X.Coprime q) (hy : X.Coprime d)
    (hp : p.Coprime q) (hr : r.Coprime d) : pre (q*d) (loss X q d p r) = 0 := by
  have h' := mixed_zero hd hq hy r
  rw [mul_comm d q] at h'
  rw [loss_pre hq hd hp hr,mixed_zero hq hd hx,h',unit_zero (Nat.mul_pos hq hd)]
  ring

theorem small_loss (hq : 0<q) (hd : 0<d) (hx : X.Coprime q) (hy : X.Coprime d)
    (hp : p.Coprime q) (hr : r.Coprime d) (t : ℕ) :
    |pre t (loss X q d p r)| ≤ fee q d / 3 := by
  have iq : 0 ≤ MX79.inv q := by unfold MX79.inv; positivity
  have id' : 0 ≤ MX79.inv d := by unfold MX79.inv; positivity
  rw [loss_pre hq hd hp hr]
  apply (abs_sub ..).trans
  apply le_trans (add_le_add_left (abs_sub ..) _)
  simp only [abs_mul,abs_neg,abs_of_nonneg iq,abs_of_nonneg id']
  exact (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right (pre_mixed hq hd hx p t) id')
      (mul_le_mul_of_nonneg_right (pre_mixed hd hq hy r t) iq))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((pre_unit (Nat.mul_pos hq hd) t).trans (MX53.submult hq hd)) iq) id')).trans_eq
        (by unfold fee D;ring)

theorem loss_weight (hq : 0<q) (hd : 0<d) (hx : X.Coprime q) (hy : X.Coprime d)
    (hp : p.Coprime q) (hr : r.Coprime d) (H M : ℕ) :
    |weight H M (loss X q d p r)| ≤ fee q d :=
  (smooth_pre (div_nonneg (fee_pos q d) (by norm_num)) (small_loss hq hd hx hy hp hr)
    H M).trans_eq (by ring)

end MX80

