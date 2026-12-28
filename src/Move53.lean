import Mathlib.NumberTheory.Harmonic.Bounds
import Moment53
open Finset Filter
noncomputable section
namespace MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX50 MX52A

def bowl (Y : ℕ) := (Y:ℝ)*(1+log Y)^4

theorem moment (Y : ℕ) : ∑ n ∈ Icc 1 Y, tau n^2 ≤ bowl Y := by
  have ha := harmonic_le_one_add_log Y
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ha
  have h₁ := moment_step Y (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => zero_le_one) (by intros;simp)
  simp only [mul_one,one_div] at h₁
  have h₂ := moment_step Y tau tau tn tn (fun _ _ => submult)
  have h₃ := h₁.trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity)) ha 2)
  have h₄ := h₂.trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ =>
    div_nonneg (tn _) (by positivity))) h₃ 2)
  unfold bowl
  rw [show (1+log Y)^4 = ((1+log Y)^2)^2 by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hp : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
  rw [←sq,←mul_div_assoc,le_div_iff₀ hp,mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hn).2) (sq_nonneg _)

def gap (X n : ℕ) := ((n:ℤ)-X).natAbs
theorem moved (X Y : ℕ) (h : X ≤ Y) :
    ∑ n ∈ Icc 1 Y, tau (gap X n)^2 ≤ 2*bowl Y := by
  let S := Icc 1 Y
  have h1 (A : Finset ℕ) (hs : A ⊆ S) (he : Set.InjOn (gap X) A) :
      ∑ n ∈ A, tau (gap X n)^2 ≤ bowl Y := by
    have hi : A.image (gap X) ⊆ insert 0 S := by
      intro u hu
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
      have hp := mem_Icc.mp (hs hn)
      rw [mem_insert]
      unfold S gap;rw [mem_Icc];omega
    rw [←sum_image (f:=fun n => tau n ^ 2) he]
    apply (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => sq_nonneg _)).trans
    rw [sum_insert (by simp [S])]
    simpa [tau,S] using moment Y
  rw [two_mul,←sum_filter_add_sum_filter_not (s:=S) (p:=fun n => n ≤ X)]
  apply add_le_add
  · apply h1 _ (filter_subset _ _)
    intro n hn k hk he
    have h₁ := (mem_filter.mp hn).2
    have h₂ := (mem_filter.mp hk).2
    unfold gap at he;omega
  · apply h1 _ (filter_subset _ _)
    intro n hn k hk he
    have h₁ := (mem_filter.mp hn).2
    have h₂ := (mem_filter.mp hk).2
    unfold gap at he;omega

theorem shifted (X Y : ℕ) (h : X ≤ Y) :
    ∑ n ∈ Icc 1 Y, tau n * tau (gap X n) ≤ 3*bowl Y := by
  have hp := moment Y
  have hh := moved X Y h
  apply le_trans (b:=∑ n ∈ Icc 1 Y, (tau n^2 + tau (gap X n)^2))
  · exact sum_le_sum fun n _ => by nlinarith [sq_nonneg (tau n - tau (gap X n))]
  rw [sum_add_distrib];linarith
end MX53
