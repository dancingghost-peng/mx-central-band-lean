import Det50
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}


def factor (H i d : ℕ) := ((M H i).n / ((Qs d).n:ℝ))^2
theorem fpos (H i d : ℕ) : 0 ≤ factor H i d := sq_nonneg _
def debitZ (H i X d R U : ℕ) (r : ℤ) (j v : ℕ) : ℝ :=
  if Pair H i X R U j v r then
    factor H i d * ∑ e ∈ tags U j v, ‖∑ x ∈ shell U j v e, line H i X d j v r x‖
  else if r ∣ (j:ℤ)-v then
    factor H i d * (∑ x ∈ plane U, line H i X d j v r x).re else 0
theorem once (H i X d R U : ℕ) (r : ℤ) (j v : ℕ) :
    |debitZ H i X d R U r j v| ≤ factor H i d *
      ∑ x ∈ plane U, ∑ k ∈ ks H i r, ‖item H i X d j v r x k‖ := by
  have h := fpos H i d
  let g := line H i X d j v r
  refine le_trans (b := factor H i d * ∑ x ∈ plane U, ‖g x‖) ?_
    (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => norm_sum_le _ _) h)
  unfold debitZ
  split
  · rw [abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ h
    exact (sum_le_sum (fun e _ => norm_sum_le (shell U j v e) g)).trans
      (le_of_eq (sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem (label j v) hx) (fun x => ‖g x‖)))
  split
  · rw [abs_mul,abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_sum_le _ _)) h
  · rw [abs_zero]; positivity

def unitCost (H i d : ℕ) := factor H i d * (2*(firstCut H i d:ℝ))^2 * (5000*(Qs d).n)
theorem upos (H i d : ℕ) : 0 ≤ unitCost H i d := by unfold unitCost factor; positivity
theorem one_pair (f : Frame H i d) (hs : Divs H) (hx : H ≤ X) (hX : X < 2*H)
    (a : Axes H i X j) (b : Axes H i X v) (R : ℕ) (r : ℤ) :
    |debitZ H i X d R (firstCut H i d) r j v| ≤
      unitCost H i d * (T H + if j = v then ((K H i).n:ℝ) else 0) := by
  have hp : 0 < j*v := Nat.mul_pos (lt_trans Nat.zero_lt_one a.big) (lt_trans Nat.zero_lt_one b.big)
  apply (once ..).trans
  let U := firstCut H i d
  have h : (plane U).card = (2*U)^2 := by rw [plane,card_product,Tile.card_freq,sq]
  unfold unitCost
  have h' : (2*(firstCut H i d:ℝ))^2 = ((plane U).card:ℝ) := by rw [h]; push_cast; rfl
  rw [h',mul_assoc (factor ..),mul_assoc (factor ..),mul_assoc ((plane U).card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (fpos ..)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hm
  by_cases he : j = v
  · rw [if_pos he]
    apply (col_same x f.location.1 hp).trans
    have ht : 0 ≤ T H := by unfold T; positivity
    gcongr
    · norm_num
    · exact le_add_of_nonneg_left ht
  rw [if_neg he,add_zero]
  have hz : 0 < (sign X j v x).natAbs := by
    simp only [sign,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    exact Nat.mul_pos (by have := f.big; omega) (discriminant f he a b hm)
  exact (col_any x f.location.1 hp hz).trans
    (mul_le_mul_of_nonneg_left (sign_card f hs hX a b hm) (by positivity))
end MX50
