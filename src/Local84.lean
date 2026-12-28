import Prime84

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

open MX54 (PrimeSW prim Ch Local value)
theorem local84 (hy : Setup H t B e y) (sw : PrimeSW H) (a : MX53.Room H)
    (hE : 0 < X*v) (he : X*v ≤ 50*H^2) (hz : (ns e δ).n ≤ H) :
    Local (cell H X e δ l hw κ) v (5*(ns e δ).n) ((logScale H)^400) := by
  intro d hd hu χ hχ
  let A := kept (cell H X e δ l hw κ) v
  have hm (z : Two) (ht : z ∈ A) : z.1 ∈ range (2*kBase e δ) :=
    mem_range.mpr (half_inside δ (live (mem_filter.mp ht).1).1).2
  have hj : jBase e ≤ H := (Nat.le_mul_of_pos_left _ (kp e δ)).trans hz
  rw [value,← sum_filter]
  change ‖∑ z ∈ A, χ (times z)‖ ≤ _
  rw [←sum_fiberwise_of_maps_to (g:=Prod.fst) hm]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun n _ => colbound (l:=l) (δ:=δ) (hw:=hw) (κ:=κ) hy sw a hE he
    (by omega) hd hu hχ n).trans
  rw [sum_const,card_range,nsmul_eq_mul,ns]
  simp only
  push_cast
  have hp := a.pos
  have hh : 1 ≤ logScale H^4 := one_le_pow₀ a.oneL
  rw [show logScale H ^404 = logScale H ^400 * logScale H ^4 by rw [←pow_add]]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (kBase e δ:ℝ)*jBase e)]

end MX84

