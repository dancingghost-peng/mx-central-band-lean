import Joint61
open Finset
noncomputable section
namespace MX61
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX52A MX59 MX60
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 16000

variable {s : Scene} {r n : ℤ} {j l k c d : ℕ} {x : ℤ × ℤ}

theorem pair (s : Scene) (r : ℤ) (k j c d : ℕ) (x : ℤ × ℤ) (n : ℤ) :
    ‖s.couple (r,(j,j),(c,d)) x k n‖ ≤ cap^2 * wt (wid s) x.1.natAbs := by
  have ho : ‖s.outer k n‖ ≤ 1 := by
    rw [Scene.outer,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,MX48.Scale.val,abs_of_nonneg (ContDiffBump.nonneg _),
      abs_of_nonneg (ContDiffBump.nonneg _)]
    exact mul_le_one₀ (ContDiffBump.le_one _) (ContDiffBump.nonneg _) (ContDiffBump.le_one _)
  rw [Scene.couple,norm_mul,norm_mul,norm_star]
  exact (mul_le_of_le_one_left (by positivity) ho).trans
    ((mul_le_mul (leg_bound s r n k j c x.1) (leg_cap s r n k j d x.2) (norm_nonneg _)
      (mul_nonneg cp (wt0 _ _))).trans (le_of_eq (by ring)))

def cost (s : Scene) := 5*(s.K.n:ℝ) * (5*s.Q.n * cap^2) * (2*wid s)
theorem cost_pos (s : Scene) : 0 ≤ cost s := by
  have := wp s
  unfold cost;positivity

theorem at_pair (hr : r ≠ 0) (hc : c ∈ s.C) (hd : d ∈ s.C) (j : ℕ) (x : ℤ × ℤ) :
    ‖s.atPair (r,(j,j),(c,d)) x‖ ≤
    5*(s.K.n:ℝ)*(5*s.Q.n/(mult c d:ℝ)* (cap^2 * wt (wid s) x.1.natAbs)) := by
  have hh := wt0 (wid s) (x.1.natAbs:ℝ)
  have hl : s.K.span.card ≤ 5*s.K.n := by
    rw [MX48.Scale.span,Nat.card_Icc]; have := s.K.pos;omega
  rw [Scene.atPair]
  apply (norm_sum_le ..).trans
  apply le_trans (b := ∑ _ ∈ s.K.span, 5*s.Q.n/(mult c d:ℝ)* (cap^2 * wt (wid s) x.1.natAbs))
  · apply sum_le_sum;intro k _
    let E := s.places.filter fun n => s.couple (r,(j,j),(c,d)) x k n ≠ 0
    have he : ∑ n ∈ s.places, s.couple (r,(j,j),(c,d)) x k n =
              ∑ n ∈ E, s.couple (r,(j,j),(c,d)) x k n :=
      (sum_subset (filter_subset _ _) (by intro n hn h;simpa [E,hn] using h)).symm
    rw [he]
    apply (norm_sum_le ..).trans
    refine (sum_le_sum (fun n (_ : n ∈ E) => pair s r k j c d x n)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (positions hr hc hd k j x) (by positivity)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)

theorem one_seed (hr : r ≠ 0) (hj : j ∈ s.S) (hl : l ∈ s.S)
    (hc : c ∈ s.C) (hd : d ∈ s.C) (hu : s.U < j) :
    ‖∑ x ∈ zeros s r j l c d, s.atPair (r,(j,l),(c,d)) x‖ ≤
      if j = l then cost s/(mult c d:ℝ)^2 else 0 := by
  by_cases w : j = l
  · subst l
    rw [if_pos rfl]
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (fun x (_ : x ∈ zeros s r j j c d) => at_pair hr hc hd j x)).trans
    simp only [←mul_sum]
    have hm := mpos c (s.aux d hd).1
    apply le_trans _ (le_of_eq (show 5*(s.K.n:ℝ)*(5*s.Q.n/(mult c d:ℝ)*
        (cap^2*(2*(wid s / mult c d)))) = cost s/(mult c d:ℝ)^2 by unfold cost;field_simp))
    gcongr
    exact scale_sum hj hc hd hu r
  rw [if_neg w]
  have he : zeros s r j l c d = ∅ := eq_empty_of_forall_notMem (fun x hx => w (lock hj hl hc hu hx).1)
  simp [he]

end MX61
