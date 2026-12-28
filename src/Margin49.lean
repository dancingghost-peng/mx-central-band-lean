import Stage49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open MX19.Estimate MX19.Estimate.Spec MX19.Bands23 MX19.Track23
open Real

open Tile
variable {H i d X R U j v n : ℕ} {B : ℝ} {r : ℤ} {b : ℝ}
theorem actual_saving {Q : Finset ℕ} (s : Small H B) (hm : ∀ q ∈ Q, Thin H B q)
    (hq : ∀ q ∈ Q, 1 < q) (hi : i ∈ indices H) (hd : d ∈ bands Q) :
    (H:ℝ)^(bOf H i d-1/125) ≤ (K H i).n * (H:ℝ)^(-(1/126:ℝ)) := by
  have hf := frame s hm hq hi hd
  let f := Classical.choice hf
  have hk : 0 < (K H i).n := (K H i).pos
  have hv := (le_logb_iff_rpow_le f.h (by positivity : (0:ℝ)<(K H i).n)).mp f.Kl
  unfold bOf
  rw [dif_pos hf]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (by positivity))
  rw [← rpow_add (zero_lt_one.trans f.h)]
  apply rpow_le_rpow_of_exponent_le f.h.le
  change f.b - 1/125 ≤ f.b-2*ε + -(1/126)
  unfold ε
  linarith

theorem tags_bound (p : Pair H i X R U j v r) (h : Lengths H i X d U j v n r b) :
    (tags U j v).card ≤ 2*(Nat.log 2 X+1) := by
  have ht : tags U j v ⊆ ({1,-1} : Finset ℤ) ×ˢ Finset.range (Nat.log 2 X+1) := by
    intro e he
    let a : Tile H i X R U j v r e := ⟨p,he⟩
    have hu := a.cap
    have hx := h.keep
    have hp : 2^e.2 ≤ X := by omega
    exact mem_product.mpr ⟨by simpa using a.sign,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hp))⟩
  apply (card_le_card ht).trans
  rw [card_product,card_range]
  exact Nat.mul_le_mul_right _ (by decide)

theorem cut_pair (p : Pair H i X R (firstCut H i d) j v r)
    (h : Lengths H i X d (firstCut H i d) j v (nextCut H i d j v) r b) :
    (Qs d).n*(H:ℝ)^α/(M H i).n < (firstCut H i d:ℝ)+1 ∧
    C H i j v*(H:ℝ)^β/(Qs d).n < 2*(2:ℝ)^nextCut H i d j v ∧
    nextCut H i d j v ≤ Nat.log 2 X := by
  have hk := (K H i).pos
  have hq := (Qs d).pos
  have hj : 0 < j := by have := p.left.big; omega
  have hv : 0 < v := by have := p.right.big; omega
  have hh := h.hh
  refine ⟨Nat.lt_floor_add_one _,?_,Nat.le_log_of_pow_le (by decide)
    (by have := h.other; omega)⟩
  let c := C H i j v*(H:ℝ)^β/(Qs d).n
  have hc : 0 < c := by unfold c C; positivity
  have hn : logb 2 c < (nextCut H i d j v:ℝ)+1 := Nat.lt_floor_add_one _
  have hx := rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hn
  rw [rpow_logb (by norm_num) (by norm_num) hc,rpow_add (by norm_num),rpow_one,
    rpow_natCast,mul_comm] at hx
  exact hx
end MX49
