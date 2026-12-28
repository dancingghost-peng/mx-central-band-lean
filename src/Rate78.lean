import Atlas78
import Exit78
import Range78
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

def K78 (H : ℕ) := rate H (3+8)
theorem scale (H : ℕ) : K78 H = logScale H ^ (134:ℝ) := by
  unfold K78 rate mesh power
  norm_num

theorem grid_size (h : MX53.Room H) (X : ℕ) :
    2 ≤ K78 H ∧ ((keys H X (K78 H)).card:ℝ) ≤ logScale H ^ (136:ℝ) := by
  have hp := h.pos
  have hl : 2 ≤ logScale H := by linarith [h.large]
  have hk : 2 ≤ K78 H := by
    rw [scale]
    exact hl.trans (Real.self_le_rpow_of_one_le h.oneL (by norm_num))
  refine ⟨hk,(key_count h (by linarith : 0<K78 H) X).trans ?_⟩
  rw [show (136:ℝ) = (134+1)+1 by norm_num,Real.rpow_add hp,Real.rpow_add hp,Real.rpow_one,←scale]
  nlinarith [mul_le_mul_of_nonneg_left hl (by nlinarith : 0 ≤ K78 H*logScale H)]

theorem edge_fix (B : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → Q ⊆ moduli H X B → t ≤ H/2 →
    (∑ q ∈ Q, |err H X t q (K78 H)|) ≤ MX76.quota H B := by
  filter_upwards [MX76.environs B,edges B 3] with H h g
  intro X t Q hl hu hs ht
  apply MX76.price_quota h
  refine ⟨h.room,sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  rw [Real.rpow_one]
  apply (g hl hu hs ht).trans
  rw [div_eq_mul_inv,←Real.rpow_neg h.room.pos.le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h.room.oneL (by norm_num)) (by positivity)
end MX78
