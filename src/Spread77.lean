import ExitWide77
import Tail77
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

def highq (H : ℕ) (B : ℝ) := exp (logScale H/2 + |B| * log (logScale H))
theorem howmany (h : MX53.Room H) (X : ℕ) (B : ℝ) :
    ((moduli H X B).card:ℝ) ≤ highq H B := by
  have hs : moduli H X B ⊆ Icc 1 ⌊highq H B⌋₊ := by
    intro q hq
    have hp := MX48.moduli_gt H X B q hq
    have ha := (abs_le.mp ((mem_filter.mp hq).2.1 : Thin H B q)).2
    refine mem_Icc.mpr ⟨hp.le,Nat.le_floor ?_⟩
    rw [highq,←Real.log_le_iff_le_exp (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self B) (log_nonneg h.oneL)]
  have hh := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (exp_pos _).le)

theorem howmanyJ (h : MX53.Room H) (ht : t ≤ H/2) (X : ℕ) (e : Ax) :
    ((J H X t e).card:ℝ) ≤ 8 * n0 e * MX53.B := by
  have he : ((J H X t e).card:ℝ) = ∑ m ∈ Icc 1 (8*n0 e), number (J H X t e) m := by
    have hz := sum_fiberwise_of_maps_to (s:=J H X t e) (t:=Icc 1 (8*n0 e))
      (g:=Four.prod) (fun i hi => (sides H X t e).2 (mem_image_of_mem _ hi)) (fun _ => (1:ℝ))
    simpa [number] using hz.symm
  rw [he]
  apply (sum_le_sum (fun m _ => few h (cols ht X e).2 m)).trans
  simp [Nat.card_Icc]

theorem sizeJ (h : MX53.Room H) (ht : t ≤ H/2) (X : ℕ) (hx : x ∈ active55 H t e) :
    ((J H X t e).card:ℝ)*x.v ≤ 8 * MX53.B * H := by
  obtain ⟨hm,_,hu⟩ := mem_filter.mp hx
  have hb : 0 ≤ MX53.B := by unfold MX53.B;positivity
  have hh : (n0 e:ℝ)*x.v ≤ H := by
    rw [prod_eq,mul_comm] at hu
    exact_mod_cast (Nat.mul_le_mul_right _ (ranges hm).2.1).trans (hu.trans (ht.trans (Nat.div_le_self _ _)))
  apply (mul_le_mul_of_nonneg_right (howmanyJ h ht X e) (Nat.cast_nonneg x.v)).trans
  linarith [mul_le_mul_of_nonneg_left hh hb]

theorem room_long (B A : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ v, MX72.Far H (breadth H) v →
    highq H B * d0 H * logScale H^A ≤ (v:ℝ) := by
  filter_upwards [MX76.environs 0,wide.eventually (eventually_ge_atTop (2*(|B|+A))),
    MX76.grow76.eventually (MX76.powergap (by norm_num [upper,gain] : upper < gain) 2),
    (tendsto_log_atTop.comp MX76.grow76).eventually (eventually_ge_atTop 1)]
    with H e hb hc ht
  intro v hv
  have hp := e.room.pos
  change 1 ≤ log (logScale H) at ht
  change 2*logScale H^upper ≤ breadth H at hc
  have hd : 0 ≤ logScale H^upper := by positivity
  have hj : 0 ≤ breadth H := by linarith
  have hz : 0<v := by
    by_contra! hf
    have : v = 0 := by omega
    rw [MX72.Far,this,Nat.cast_zero,log_zero] at hv
    linarith [mul_pos (by positivity : 0 < |breadth H| + 405)
      (by linarith : 0 < log (logScale H))]
  apply le_trans _ (exp_log (by positivity : (0:ℝ)<v)).le
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (MX76.smallfl (logScale H^upper)) (exp_pos _).le)
    (Real.rpow_nonneg hp.le A))
  rw [Real.rpow_def_of_pos hp A,←exp_add,←exp_add,exp_le_exp]
  apply le_trans _ hv
  rw [abs_of_nonneg hj]
  linarith [mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ log (logScale H)),
    mul_le_mul_of_nonneg_left ht hj]
end MX77
