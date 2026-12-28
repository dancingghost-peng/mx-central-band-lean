import Outer55
import Debit55
open Finset Filter
noncomputable section
namespace MX55
open MX MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

/-- The four-axis selection and the last seven lines do not depend on mesh width. -/
def fixed (H : ℕ) := table H (W:=1) (by decide)
theorem table_eq (H : ℕ) (hw : 0 < W) : table H hw = fixed H := rfl

def charge55 (H X : ℕ) (b : ℝ) (t : ℕ) := last7 (fixed H) X t (moduli H X b)
def price55 (H X : ℕ) (b : ℝ) :=
  (insert 0 ((Icc (H/3) (H/2)).image (charge55 H X b))).max' (insert_nonempty ..)
def C55 : ℝ := 168+43*MX53.B^3
theorem C_pos : 0 < C55 := by have := MX53.bp;unfold C55;positivity

theorem price_difference (b : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ hw : 0 < width H,
      0 ≤ price54 H hw X (moduli_gt H X b) - price55 H X b ∧
      price54 H hw X (moduli_gt H X b) - price55 H X b ≤ C55*size H 8 := by
  filter_upwards [room53,MX50.divs,first_four] with H a hd ff
  intro X hx hX hw
  have hl := a.pos
  have hp : 0 ≤ size H 8 := by unfold size; positivity
  have hc : 0 ≤ C55*size H 8 := mul_nonneg C_pos.le hp
  have hb := MX53.bp
  let g := charges54 H hw X (moduli_gt H X b)
  have eq (t : ℕ) : g t =
      max (first4 (fixed H) X t (moduli H X b) + charge55 H X b t) (fringe H hw X t b) := by
    unfold g charges54
    rw [debit_eq]
    rfl
  constructor
  · rw [sub_nonneg]
    have he : price55 H X b ≤ price54 H hw X (moduli_gt H X b) + 0 := by
      apply prefix_upper _ (charge55 H X b) g le_rfl
      intro t _
      rw [add_zero,eq]
      apply le_max_of_le_left
      apply le_add_of_nonneg_left
      unfold first4 cost
      positivity
    simpa only [add_zero] using he
  rw [sub_le_iff_le_add,add_comm]
  apply prefix_upper _ g (charge55 H X b) hc
  intro t ht
  have hu := (mem_Icc.mp ht).2
  rw [eq]
  apply max_le
  · rw [add_comm]
    apply add_le_add le_rfl
    apply (ff X t hx hX hu (fixed H) _ (small_moduli ..)).trans
    unfold C55
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp
  apply (outer a hd hw b hx hX hu).trans
  apply le_add_of_nonneg_of_le (show 0 ≤ charge55 H X b t from last_nonneg ..)
  unfold C55
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hp

end MX55
