import Price84
import Extract84

open Finset Filter
noncomputable section
namespace MX84
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d W : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

theorem first84 (a:MX53.Room H) (hv:size3 e δ≤H) (hq:∀ q∈Q,1<q) (hc:∀ q∈Q,X.Coprime q)
    (hk : κ∈(grid H X e δ l hw).good (Labels.lower H) t)
    (hh : size H 191 < total (cell H X e δ l hw κ) (band Q d) X t) :
    4*price H e δ d < charge H X e δ l hw κ hq d := by
  by_contra! fail
  have hu := rect_cell (full_label H X e δ l hw) κ
  have hcell (x:Four) (he:x∈cell H X e δ l hw κ) : 1≤x.prod ∧ x.prod ≤t := by
    have := (mem_filter.mp hk).2 x he
    omega
  have hi := first_square hu hcell X (band Q d)
  apply hh.not_ge
  apply hi.trans
  apply le_trans _ (one_price a (M:=m0 e) (N:=(ns e δ).n) hv (Qs d).pos)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  have hp : 0≤energy (cell H X e δ l hw κ) X (band Q d) := by
    unfold energy; exact sum_nonneg fun _ _ => sq_nonneg _
  have hl := a.pos
  exact mul_le_mul (mul_le_mul (MX50.q_count Q d) (beta_cost a X e δ l hw κ)
    (by unfold beta2;positivity) (by positivity)) ((energy_le hq hc).trans fail) hp (by positivity)

end MX84

