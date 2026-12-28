import Core80
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

variable {v w : ℕ → ℝ}
theorem step_pre (n : ℕ) (f : ℕ → ℝ) :
    pre (n+1) f = pre n f + f (n+1) := by
  have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext m; simp only [mem_Icc,mem_insert];omega
  rw [pre,pre,he,sum_insert (by simp),add_comm]

theorem abel (hv : Monotone v) (hw : Antitone w)
    (av : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (aw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (ha : 0 ≤ A) (hf : ∀ k, |pre k f| ≤ A) (n : ℕ) :
    |pre n (fun i => v i*w i*f i)| ≤ 3*A := by
  suffices hs : |pre n (fun i => v i*w i*f i) - v n*w n*pre n f| ≤
      (1 + v n - w n)*A by
    have hp := (av n).1
    have hq := (aw n).1
    have ht : |v n*w n*pre n f| ≤ 1*A := by
      rw [abs_mul,abs_of_nonneg (mul_nonneg hp hq)]
      exact mul_le_mul (mul_le_one₀ (av n).2 hq (aw n).2) (hf _) (abs_nonneg _) zero_le_one
    exact (le_trans (le_of_eq (congrArg abs (sub_add_cancel _ (v n*w n*pre n f)).symm))
      (abs_add_le ..)).trans ((add_le_add hs ht).trans (by nlinarith [(av n).2]))
  induction n with
  | zero =>
    have := (av 0).1
    have := (aw 0).2
    simp [pre]
    exact mul_nonneg (by linarith) ha
  | succ n ih =>
    have hp := hv (Nat.le_succ n)
    have hq := hw (Nat.le_succ n)
    have hv' := av n
    have hw' := aw (n+1)
    have hd : |v n*w n - v (n+1)*w (n+1)| ≤ v (n+1)-v n + (w n-w (n+1)) := by
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hw'.2),
        mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hv'.2)]
    rw [step_pre,step_pre n f]
    rw [show pre n (fun i => v i*w i*f i) + v (n+1)*w (n+1)*f (n+1) -
      v (n+1)*w (n+1)*(pre n f + f (n+1)) =
      (pre n (fun i => v i*w i*f i) - v n*w n*pre n f) +
      (v n*w n - v (n+1)*w (n+1))*pre n f by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact (add_le_add ih (mul_le_mul hd (hf n) (abs_nonneg _) ((abs_nonneg _).trans hd))).trans_eq
      (by ring)

theorem smooth_pre (ha : 0 ≤ A) (hf : ∀ k, |pre k f| ≤ A) (H M : ℕ) :
    |weight H M f| ≤ 3*A := by
  apply abel (v:=fun i : ℕ => smoothTransition (rise H M i))
    (w:=fun i : ℕ => smoothTransition (fall M i)) _ _
    (fun _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩)
    (fun _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩) ha hf (pad M)
  · intro i j hij
    exact smoothTransition.monotone (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by positivity)) (Nat.cast_nonneg _))
  intro i j hij
  exact smoothTransition.monotone (sub_le_sub_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij)
      (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg _)) _)

end MX80

