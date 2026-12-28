import Both50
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

variable {j v U D : ℕ} {r : ℤ}


theorem t_one (f : Frame H i d) : 1 ≤ T H := one_le_rpow f.h.le (by norm_num)
theorem absorb (f : Frame H i d) : 2*(J H i:ℝ)*T H+2*(K H i).n ≤
    3*(T H)^2*(K H i).n := by
  have hj := f.jp
  have hk := (K H i).pos
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have h : (J H i:ℝ) ≤ T H*(K H i).n := by
    unfold T
    rw [←logb_le_logb hh (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      logb_rpow hp hh.ne']
    have := f.Kl
    unfold ε at *
    linarith [f.Jh,f.box.jk]
  have ht := t_one f
  have hv := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ T H)
  have h₂ : 2 ≤ T H := by
    rw [T,←logb_le_iff_le_rpow hh (by norm_num)]
    exact f.tiny.trans (by unfold ε;norm_num)
  have hl := mul_le_mul_of_nonneg_right (show 2 ≤ (T H)^2 by nlinarith) (Nat.cast_nonneg (α:=ℝ) (K H i).n)
  linarith

def squareZ (diag : Bool) (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (d D m : ℕ) (b : ℝ) :=
  let R := radius H i d D
  let S := shortAxis (cell H i hw X κ)
  2 * ∑ r ∈ (records (cover H i hw X κ hq d) R).image Rec.r, ∑ j ∈ S, ∑ v ∈ S,
    takeFee diag H i hw X κ hq d D m b r j v
theorem v_sum (f : Frame H i d) (hs : Divs H) (hx : H ≤ X) (hX : X < 2*H)
    (hj : j ∈ shortAxis (cell H i hw X κ)) (diag : Bool) (m : ℕ) (b : ℝ)
    (hr : r ∈ (records (cover H i hw X κ hq d) (radius H i d D)).image Rec.r) :
    ∑ v ∈ shortAxis (cell H i hw X κ), |takeFee diag H i hw X κ hq d D m b r j v| ≤
      unitCost H i d * (3*(T H)^2*(K H i).n) := by
  have ht := t_one f
  apply (sum_le_sum fun v hv => take_le f hs hx hX hr hj hv diag m b).trans
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos hj]
  apply mul_le_mul_of_nonneg_left _ (upos ..)
  exact (add_le_add (mul_le_mul_of_nonneg_right (j_count H i hw X κ) (by linarith : 0 ≤ T H)) le_rfl).trans (absorb f)


def zBound (H i d : ℕ) := 2*(16*rate H i d)*(2*J H i)*
    (unitCost H i d * (3*(T H)^2*(K H i).n))
theorem z_le (f : Frame H i d) (hs : Divs H) (hx : H ≤ X) (hX : X < 2*H)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (D : ℕ) (diag : Bool) (m : ℕ) (b : ℝ) :
    |squareZ diag H i hw X κ hq d D m b| ≤ zBound H i d := by
  let R := radius H i d D
  unfold squareZ
  dsimp only
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have tr {ι : Type} (A : Finset ι) (w : ι → ℝ) : |∑ i ∈ A, w i| ≤ ∑ i ∈ A, |w i| :=
    abs_sum_le_sum_abs w A
  apply (mul_le_mul_of_nonneg_left ((tr _ _).trans
    (sum_le_sum (fun _ _ => (tr _ _).trans (sum_le_sum fun _ _ => tr _ _)))) (by norm_num : (0:ℝ) ≤ 2)).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun r hr =>
    sum_le_sum (fun j hj => v_sum f hs hx hX hj diag m b hr))) (by norm_num : (0:ℝ) ≤ 2)).trans
  simp only [sum_const,nsmul_eq_mul]
  have h := upos H i d
  rw [zBound,mul_assoc (2:ℝ) _ (2*J H i:ℝ),mul_assoc (2:ℝ),mul_assoc (16*rate H i d)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (r_count (H:=H) (X:=X) (i:=i) (d:=d) hw κ hq R)
    (mul_le_mul_of_nonneg_right (j_count H i hw X κ) (by positivity)) (by positivity)
    (mul_nonneg (by norm_num) (rpos ..))) (by norm_num)

def innerBound (H i d : ℕ) := Real.sqrt ((400*rate H i d*(N H i).n*(K H i).n)*
    ((T H)^2*zBound H i d))
def outerBound (H i d : ℕ) := Real.sqrt ((2*T H)^4 *
    ((2*T H)^4*(2*(Qs d).n)*(5*(M H i).n*T H^2)*innerBound H i d))
end MX50
