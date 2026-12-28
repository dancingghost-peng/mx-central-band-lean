import Kernel
open Finset
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {I : Finset ℕ} {w : ℕ → ℝ} {eig : ℕ → ℕ → ℝ} {B : ℝ}
    {M : ℕ → ℕ → ℝ} {D : ℕ} {rows : Finset Row}

theorem TraceIdentity.real_rows (tr : TraceIdentity I w eig B M)
    (hB : 0 ≤ B) (b : Row → ℝ)
    (cap : ∀ p ∈ rows, index p ≠ 0 ∧ (index p).divisors.card ≤ D) :
    (∑ i ∈ I, w i * (∑ p ∈ rows, b p * eig i (index p))^2) ≤
    B * (D * ∑ p ∈ rows, (b p)^2) +
      ∑ p ∈ rows, ∑ q ∈ rows, b p*b q*M (index p) (index q) := by
  have hpos : ∀ n ∈ rows.image index, 0 < n := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact Nat.pos_of_ne_zero (cap p hp).1
  have h := tr.apply_form _ hpos (column rows b)
  simp_rw [project_linear] at h
  apply h.trans
  apply add_le_add (diag_bound rows b D hB cap)
  apply le_of_eq
  unfold form
  simp only [mul_assoc, ← mul_sum]
  have eq (m : ℕ) := project_linear rows b (M m)
  simp_rw [eq]
  exact project_linear rows b (fun m => ∑ q ∈ rows, b q * M m (index q))

theorem TraceIdentity.complex_rows (tr : TraceIdentity I w eig B M)
    (hB : 0 ≤ B) (b : Row → ℂ)
    (cap : ∀ p ∈ rows, index p ≠ 0 ∧ (index p).divisors.card ≤ D) :
    (∑ i ∈ I, w i * ‖∑ p ∈ rows, b p * (eig i (index p):ℂ)‖^2) ≤
    B * (D * ∑ p ∈ rows, ‖b p‖^2) +
      (∑ p ∈ rows, ∑ q ∈ rows, (b p*star (b q))*(M (index p) (index q):ℂ)).re := by
  have hr := tr.real_rows hB (fun p => (b p).re) cap
  have hI := tr.real_rows hB (fun p => (b p).im) cap
  have h := add_le_add hr hI
  rw [add_add_add_comm, ← mul_add B,← mul_add (D:ℝ)] at h
  have eq (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  have he (z w : ℂ) (t : ℝ) :
      ((z*star w)*(t:ℂ)).re = z.re*w.re*t + z.im*w.im*t := by
    simp [Complex.mul_re,add_mul]
  simp only [eq,Complex.re_sum,Complex.im_sum,he,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,zero_add,mul_add,sum_add_distrib]
  simpa only [mul_add] using h
end MX18
