import Aim78
import Unit78
open Finset Filter
noncomputable section
namespace MX78
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
variable {H d X M N k j D p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX77 (m0 n0 J bigAt colsAt freeCost y0 d0 breadth admissible)
open MX48 (cut rough)
variable {A : Finset Four} {a b : Four}

def value (H X t q : ℕ) (e : Ax) (f : ℕ → ℝ) :=
  grid (J H X t (face H t e)) (first H (face H t e)) (last t (face H t e)) X q f
def scatter (H X t q : ℕ) (f : ℕ → ℝ) :=
  (1:ℝ)/4 * ∑ e ∈ flying H t, value H X t q e f

theorem whole (B Pwr : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → Q ⊆ moduli H X B → t ≤ H/2 →
    (∑ q ∈ Q, |scatter H X t q (unit (y0 H) X)|) ≤ H / logScale H^Pwr := by
  filter_upwards [MX53.room53,unit_price B (Pwr+8)] with H h hp
  intro X t Q hl hu hs ht
  have hh : 2≤H := h.big
  have hi : t<X := by omega
  have he : ((flying H t).card:ℝ) ≤ logScale H^8 :=
    (Nat.cast_le.mpr (card_le_card (fly_sub H t))).trans (MX55.tag_bound h)
  let f := unit (y0 H) X
  apply le_trans (b:=∑ q ∈ Q, ∑ e ∈ flying H t, |value H X t q e f|)
  · apply sum_le_sum
    intro q _
    rw [scatter,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : |(1:ℝ)/4|≤1)).trans
      (abs_sum_le_sum_abs ..)
  rw [sum_comm]
  apply le_trans (b:=∑ _e ∈ flying H t, (H:ℝ)/logScale H^(Pwr+8))
  · apply sum_le_sum
    intro e hmem
    obtain ⟨x,hx,hv⟩ := witness hmem
    exact hp hl hu hs ht hx hv (safe hi H _)
  rw [sum_const,nsmul_eq_mul]
  have hn := h.pos
  apply (mul_le_mul_of_nonneg_right he (by positivity)).trans
  rw [Real.rpow_add hn,show logScale H^(8:ℝ) = logScale H^(8:ℕ) by norm_cast]
  field_simp
  <;> exact le_rfl

theorem paid (B : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → Q ⊆ moduli H X B → t ≤ H/2 →
    (∑ q ∈ Q, |scatter H X t q (unit (y0 H) X)|) ≤ MX76.quota H B := by
  filter_upwards [MX76.environs B,whole B (9/4)] with H h g
  intro X t Q hl hu hs ht
  apply MX76.price_quota h
  refine ⟨h.room,sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  rw [Real.rpow_one,show (-9/4:ℝ) = -(9/4) by ring,Real.rpow_neg h.room.pos.le,←div_eq_mul_inv]
  exact g hl hu hs ht
end MX78
