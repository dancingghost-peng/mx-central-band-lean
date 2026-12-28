import PowerB72
open Finset Filter
noncomputable section
namespace MXB72
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}

open MX52A MX53

def major (H i d : ℕ) := zBound H i d + offBound H i d + firstCap H i d
theorem major_pos (H i d : ℕ) : 0 ≤ major H i d := by
  have h := nonneg H i d
  unfold major offBound zBound firstCap deltaH MX50.unitCost MX50.factor MX50.rate T
  positivity

theorem real_square_bound (w : Weil42) (f : Frame H i d) (hs : TinyDiv H)
    (ht : Divs H) (hu : Uniform H) (p : Prep H MX52.order) (hx : H ≤ X) (hX : X < 2*H)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (D : ℕ) :
    let a := (MX49.plan H i hw X D hq d).a κ
    enlarged (cover H i hw X κ hq d) (M H i).test X (radius H i d D) a.T a.W ≤
      major H i d := by
  have h := MXB72.first_square f p hw κ hq X D
  rw [chosen_window H i hw X D hq d κ f.location.2.1] at h ⊢
  apply (enlarged_to_shells (hw:=hw) (X:=X) (κ:=κ) (hq:=hq) (R:=radius H i d D)
    f.location.2.1 f.first_info.1 MX52.order).trans
  apply add_le_add _ (le_of_abs_le h)
  simp only [Complex.re_sum]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun r hr =>
    sum_le_sum fun j hj => sum_le_sum fun v hv => paid_le w f hs hu hX hr hj hv)
    (by norm_num : (0:ℝ) ≤ 2)).trans
  simp only [sum_add_distrib, mul_add]
  exact add_le_add (le_of_abs_le (z_le f ht hx hX hw κ hq D true 0 0))
    (extra_le f hs X κ hw _)

theorem root_le (f : Frame H i d) (a : Room H) :
    √(weightSq H i d * major H i d) ≤ 2 * nearCap H i d := by
  have hr : 0 ≤ reserve H i d := by unfold reserve MX50.rate T; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (reserve_le a i d) (by norm_num : (0:ℝ) ≤ 2))
  rw [Real.sqrt_le_left (by positivity),major,mul_add,mul_add]
  linarith only [off_room f,zero_room f,tail_room f,sq_nonneg (reserve H i d)]

theorem second_root (w : Weil42) (f : Frame H i d) (hs : TinyDiv H) (ht : Divs H)
    (hu : Uniform H) (p : Prep H MX52.order) (a : Room H) (hx : H ≤ X) (hX : X < 2*H)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (D : ℕ) :
    let u := (MX49.plan H i hw X D hq d).a κ
    let h := cover H i hw X κ hq d
    let r := radius H i d D
    √((((records h r).image Rec.key).card:ℝ) *
      (u.B^2 * enlarged h (M H i).test X r u.T u.W)) ≤ 2 * nearCap H i d := by
  apply le_trans _ (root_le f a)
  apply Real.sqrt_le_sqrt
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (real_square_bound w f hs ht hu p hx hX hw κ hq D) (sq_nonneg _)) (Nat.cast_nonneg _)).trans
  rw [chosen_window H i hw X D hq d κ f.location.2.1,weightSq,mul_assoc _ ((deltaH H)^2)]
  have hm := mult_lew f hs hw X κ
  have hk := MX50.key_count (H:=H) (i:=i) (X:=X) (d:=d) hw κ hq (radius H i d D)
  exact mul_le_mul hk (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2)
    (major_pos H i d)) (mul_nonneg (sq_nonneg _) (major_pos ..)) (by unfold MX50.rate; positivity)

end MXB72

