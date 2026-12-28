import Rate50
import Residual50
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}


theorem separate {x y z : ℝ} (h : x ≤ y+z) :
    Real.sqrt x ≤ Real.sqrt y + Real.sqrt z := by
  rw [Real.sqrt_le_left (by positivity)]
  have h₁ (t : ℝ) : t ≤ Real.sqrt t ^ 2 := by
    rcases le_total t 0 with ht|ht
    · exact ht.trans (sq_nonneg _)
    exact (Real.sq_sqrt ht).symm.le
  nlinarith [h₁ y,h₁ z,mul_nonneg (Real.sqrt_nonneg y) (Real.sqrt_nonneg z)]

theorem roots {x y z : ℝ} (h : |x-y| ≤ z) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt z := by
  obtain ⟨ha,hb⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith [separate (x:=y) (y:=x) (z:=z) (by linarith)],
    by linarith [separate (x:=x) (y:=y) (z:=z) (by linarith)]⟩

theorem sq_split (diag : Bool) (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d D m₁ m₂ : ℕ) (b : ℝ) :
    squareBill H i hw X κ hq d D m₁ m₂ b =
    reducedSquare diag H i hw X κ hq d D m₁ m₂ b + squareZ diag H i hw X κ hq d D m₂ b := by
  simp only [squareBill,reducedSquare,keep,squareZ,sum_sub_distrib]
  ring

theorem inner_le (diag : Bool) (f : Frame H i d) (hs : Divs H) (hx : H ≤ X) (hX : X < 2*H)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (D m₁ m₂ : ℕ) :
    |MX49.invoice H i hw X κ hq d D m₁ m₂ - billR diag H i hw X κ hq d D m₁ m₂| ≤ innerBound H i d := by
  unfold MX49.invoice billR innerBound
  dsimp only
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  apply roots
  rw [sq_split,mul_add,mul_add,add_sub_cancel_left,abs_mul,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (sq_nonneg _)]
  rw [chosen_window H i hw X D hq d κ f.location.2.1]
  have hm := mult_le f hs hw X κ
  have hk := MX50.key_count (H:=H) (i:=i) (X:=X) (d:=d) hw κ hq (radius H i d D)
  have hz : 0 ≤ zBound H i d := by unfold zBound rate unitCost factor; positivity
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (z_le f hs hx hX hw κ hq D diag m₂ (bOf H i d)) (sq_nonneg _)) (Nat.cast_nonneg _)) ?_
  exact mul_le_mul hk (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) hz)
    (by positivity) (by unfold rate; positivity)

end MX50
