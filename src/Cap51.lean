import Residual51
open Finset Filter
noncomputable section
namespace MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}


theorem square_le (w : Weil42) (f : Frame H i d) (hs : Divs H) (hu : Uniform H)
    (hX : X < 2*H) (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (D m₁ m₂ : ℕ) (b : ℝ) :
    |reducedSquare true H i hw X κ hq d D m₁ m₂ b -
      square51 H i hw X κ hq d D m₁ m₂ b| ≤ squareCap H i d := by
  let G := (records (cover H i hw X κ hq d) (radius H i d D)).image Rec.r
  have hh := project f hs (shortAxis (cell H i hw X κ)) (fun _ h => axis h)
    (j_count H i hw X κ) G (changeRow H i hw X κ hq d D m₂ b) (nonneg H i d)
    (fun r hr j hj v hv => active w f hs hu hX hr hj hv m₂ b)
  simp only [reducedSquare,square51,add_sub_add_right_eq_sub,←mul_sub,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),squareCap,←sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

def innerCap (H i d : ℕ) := Real.sqrt ((400*rate H i d*(N H i).n*(K H i).n)*
    ((T H)^2*squareCap H i d))
def outerCap (H i d : ℕ) := Real.sqrt ((2*T H)^4 *
    ((2*T H)^4*(2*(Qs d).n)*(5*(M H i).n*T H^2)*innerCap H i d))

theorem bill_le (w : Weil42) (f : Frame H i d) (hs : Divs H) (hu : Uniform H) (hX : X < 2*H)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (D m₁ m₂ : ℕ) :
    |billR true H i hw X κ hq d D m₁ m₂ - bill51 H i hw X κ hq d D m₁ m₂| ≤ innerCap H i d := by
  unfold billR bill51 innerCap
  dsimp only
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  apply roots
  rw [←mul_sub,←mul_sub,abs_mul,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (sq_nonneg _)]
  rw [chosen_window H i hw X D hq d κ f.location.2.1]
  have hm := mult_le f hs hw X κ
  have hk := MX50.key_count (H:=H) (i:=i) (X:=X) (d:=d) hw κ hq (radius H i d D)
  have hz : 0 ≤ squareCap H i d := by unfold squareCap volume51 each MX50.factor MX48.cut per T; positivity
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (square_le w f hs hu hX hw κ hq D m₁ m₂ (bOf H i d)) (sq_nonneg _)) (Nat.cast_nonneg _)) ?_
  exact mul_le_mul hk (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) hz)
    (by positivity) (by unfold MX50.rate; positivity)


end MX51
