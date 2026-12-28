import Prune55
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

theorem endpoint (a : Room H) (hi : i ∈ indices H) (hw : 0 < width H)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) (hq : Q ⊆ Icc 1 H) :
    (((lab H i).grid hw).prune X).endpoint Q X t ≤ 40*MX53.B^3*size H 18 := by
  let g := ((lab H i).grid hw).prune X
  have hw' : (g.width t:ℝ) ≤ 32*size H (2*18+4) := by
    change (↑(2*(15*t/width H+1)):ℝ) ≤ _
    push_cast
    exact width_le a ht
  have hb := MX53.bp
  unfold Grid.endpoint
  apply (mul_le_mul (div_le_div_of_nonneg_right (grid_cap (hw:=hw) a hi X) (by norm_num : (0:ℝ) ≤ 4))
    (short_bound a hx hX hq hw') (by unfold Grid.mainCost;positivity) (by positivity)).trans
  exact le_of_eq (by ring)

def fringe (H : ℕ) (hw : 0 < width H) (X t : ℕ) (b : ℝ) :=
  ∑ i ∈ indices H, ∑ d ∈ bands (moduli H X b),
    amount54 H i hw X (moduli_gt H X b) d t

theorem outer (a : Room H) (hd : Divs H) (hw : 0 < width H) (b : ℝ)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) :
    fringe H hw X t b ≤ 43*MX53.B^3*size H 8 := by
  have hl := a.pos
  have hb := MX53.bp
  let d0 := 43*MX53.B^3*size H 18
  have h₀ : 0 ≤ d0 := by unfold d0 size; positivity
  have price (i : ℕ) (hi : i ∈ indices H) (d : ℕ) :
      amount54 H i hw X (moduli_gt H X b) d t ≤ d0 := by
    rw [amount_eq]
    have hq : band (moduli H X b) d ⊆ Icc 1 H :=
      fun _ h => small_moduli H X b (mem_filter.mp h).1
    apply (add_le_add (endpoint a hi hw hx hX ht hq)
      (pruning (hw:=hw) a hd hi hx hX ht hq)).trans
    unfold d0;exact le_of_eq (by ring)
  unfold fringe
  apply (sum_le_sum fun i hi => (sum_le_sum fun d (_ : d ∈ bands (moduli H X b)) => price i hi d)).trans
  simp only [sum_const,nsmul_eq_mul]
  apply (mul_le_mul (counts a).1 (mul_le_mul_of_nonneg_right ((counts a).2 X b) h₀)
    (by positivity) (by positivity)).trans
  unfold d0 size
  exact le_of_eq (by field_simp)

end MX55
