import Dust78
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

def mesh (H : ℕ) (F : ℝ) := logScale H ^ (F+2)
theorem mesh_price (F : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {e : Ax}, H ≤ X → t ≤ H/2 →
    (((debris H X t e (mesh H F)).image pos).card:ℝ) ≤ X * logScale H^(-F) := by
  filter_upwards [MX53.room53,y_grows (F+2),MX76.grow76.eventually
    (eventually_ge_atTop (64*MX53.B))] with H h hy hg
  intro X t e hl ht
  have hp := h.pos
  have hk : 0 < mesh H F := by unfold mesh;positivity
  apply (Nat.cast_le.mpr card_image_le).trans
  apply le_of_mul_le_mul_right _ hk
  apply (total_edge h hk hy ht X e).trans
  rw [mesh,mul_assoc (X:ℝ),←Real.rpow_add hp,show -F+(F+2)=2 by ring,Real.rpow_two]
  have hh : (H:ℝ) ≤ X := Nat.cast_le.mpr hl
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul hg hh (Nat.cast_nonneg _) hp.le) hp.le]

def power (A : ℝ) := 2*(A+1+4)+100
def rate (H : ℕ) (A : ℝ) := mesh H (power A)
theorem edge_price (A : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ} (e : Ax),
    H ≤ X → X < 2*H → Q ⊆ Icc 1 X → t ≤ H/2 →
    (∑ q ∈ Q, |read X (debris H X t e (rate H A)) q|) ≤ H/logScale H^A := by
  filter_upwards [MX76.environs 0,mesh_price (power A),
    MX76.grow76.eventually (eventually_ge_atTop MX53.B)] with H h hg hb
  intro X t Q e hl hu hs ht
  have hn := h.room.big
  have hi : t<X := by omega
  have hp := h.room.pos
  have hh := taxP_le (A+1) h hl hu (positions hi e H (rate H A)) (hg hl ht) hs
  apply (projected h.room (MX77.cols ht X e).2 (debris_sub H X t e _) (positions hi e H _) Q).trans
  apply (mul_le_mul_of_nonneg_left hh (by unfold MX53.B;positivity)).trans
  rw [Real.rpow_add hp,Real.rpow_one,←mul_div_assoc,←div_div,div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hp).mpr (by
    linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg H)])) (by positivity)
end MX78
