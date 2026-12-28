import Rows52
open Finset Filter
noncomputable section
namespace MX52
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}

variable {m₂ : ℕ}
def squareCap (H i d : ℕ) : ℝ :=
  2*(16*rate H i d * (2*J H i * (2*J H i * each H i d)))
theorem square_le (f : Frame H i d) (hi : i ∈ indices H) (hu : Ready H m₂)
    (hx : H ≤ X) (hX : X < 2*H) (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (D m₁ : ℕ) (b : ℝ) :
    |MX51.square51 H i hw X κ hq d D m₁ m₂ b -
      square52 H i hw X κ hq d D m₁ b| ≤ squareCap H i d := by
  have ht := nonneg H i d
  simp only [MX51.square51,square52,add_sub_add_right_eq_sub,←mul_sub,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),squareCap]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_diff _ _ _ (by positivity) (r_count (H:=H) (i:=i) (X:=X) (d:=d) hw κ hq _)
  intro r hr
  apply sum_diff _ _ _ (by positivity) (j_count H i hw X κ)
  intro j _
  apply sum_diff _ _ _ ht (j_count H i hw X κ)
  intro v _
  obtain ⟨x,he,rfl⟩ := mem_image.mp hr
  exact on_row f hi hu hx hX (rec_info he).2.1 D j v b

def innerCap (H i d : ℕ) := Real.sqrt ((400*rate H i d*(N H i).n*(K H i).n)*
    ((T H)^2*squareCap H i d))
def outerCap (H i d : ℕ) := Real.sqrt ((2*T H)^4 *
    ((2*T H)^4*(2*(Qs d).n)*(5*(M H i).n*T H^2)*innerCap H i d))

theorem bill_le (f : Frame H i d) (hi : i ∈ indices H) (hs : Divs H) (hu : Ready H m₂)
    (hx : H ≤ X) (hX : X < 2*H)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (D m₁ : ℕ) :
    |MX51.bill51 H i hw X κ hq d D m₁ m₂ - bill52 H i hw X κ hq d D m₁| ≤ innerCap H i d := by
  unfold MX51.bill51 bill52 innerCap
  dsimp only
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  apply roots
  rw [←mul_sub,←mul_sub,abs_mul,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (sq_nonneg _)]
  rw [chosen_window H i hw X D hq d κ f.location.2.1]
  have hm := mult_le f hs hw X κ
  have hk := MX50.key_count (H:=H) (i:=i) (X:=X) (d:=d) hw κ hq (radius H i d D)
  have hz : 0 ≤ squareCap H i d := by unfold squareCap each MX50.factor MX50.rate loss; positivity
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (square_le f hi hu hx hX hw κ hq D m₁ (bOf H i d)) (sq_nonneg _)) (Nat.cast_nonneg _)) ?_
  exact mul_le_mul hk (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) hz)
    (by positivity) (by unfold MX50.rate; positivity)



end MX52
