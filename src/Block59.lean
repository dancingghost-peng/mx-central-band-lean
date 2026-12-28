import Modes59
import Real59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

open MX49
variable {H : ℕ} {δ Y L : ℝ}

structure Block (H : ℕ) (δ : ℝ) where
  r : Box H δ
  neg : Bool
  p : Pair → Ax
  Y : ℝ
  σ : ℝ
  u : ℤ
  L : ℝ
  low : 1 ≤ L
  pos : 0 < Y
  freq : Y*r.F/r.scale ≤ L
  jet : ∀ x ∈ r.E, (p x).Small L

def Block.value (d : Block H δ) := d.r.modes d.neg d.p d.Y d.σ d.u
def Block.charge (d : Block H δ) := d.Y*d.L^211*d.r.price

theorem block_bound (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ d : Block H δ, ‖d.value‖ ≤ C*d.charge := by
  obtain ⟨C,hc,h⟩ := real_box hd
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with H h
  intro d
  have he := h d.r d.neg d.p (col d.r.P d.σ d.u) d.low d.pos d.freq d.jet
    (fun l _ => (col_one ..).le)
  rw [Block.value,match_modes _ _ _ d.pos,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos d.pos]
  exact (mul_le_mul_of_nonneg_left he d.pos.le).trans (le_of_eq (by unfold Block.charge;ring))

theorem all_bins (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ (I : Finset ℕ)
       (d : ℕ → Block H δ) (w : ℕ → ℂ),
       ‖∑ i ∈ I, w i*(d i).value‖ ≤ C*∑ i ∈ I, ‖w i‖*(d i).charge := by
  obtain ⟨C,hc,h⟩ := block_bound hd
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with H h
  intro I d w
  rw [mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

end MX59
