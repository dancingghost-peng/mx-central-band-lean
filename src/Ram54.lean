import Split54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
open MX52 MX52A

variable {q y : ℕ}

theorem permute (hq : 1 < q) (hy : y ∈ units q) :
    root 1 q y ∈ units q ∧ y * root 1 q y ≡ 1 [MOD q] := by
  have hv : 1 < q ∧ y.Coprime q := ⟨hq,(mem_filter.mp hy).2⟩
  have he : y * root 1 q y ≡ 1 [MOD q] := root_eq hq hv.2
  refine ⟨mem_filter.mpr ⟨?_,(Nat.coprime_mul_iff_left.mp
    (show (y*root 1 q y).Coprime q from he.gcd_eq.trans (Nat.coprime_one_left q))).2⟩,he⟩
  rw [root,dif_pos hv,one_mul]
  exact mem_range.mpr (Classical.choose_spec (Nat.exists_mul_mod_eq_one_of_coprime hv.2 hv.1)).1

theorem twice (hq : 1 < q) (hy : y ∈ units q) :
    root 1 q (root 1 q y) = y := by
  obtain ⟨h₁,h₂⟩ := permute hq hy
  obtain ⟨h₃,h₄⟩ := permute hq h₁
  rw [mul_comm] at h₄
  have ht := Nat.ModEq.cancel_right_of_coprime (mem_filter.mp h₁).2.symm (h₄.trans h₂.symm)
  rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp h₃).1),
    Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)] at ht
  exact ht

theorem const_sum (hq : 1 < q) (t : MX48.Scale) (X : ℕ) (h : ℤ) :
    ∑ y ∈ units q, freqTerm t.test q (root X q y) h =
      (((q:ℝ):ℂ)⁻¹ * 𝓕 t.test.f (h/(q:ℝ))) * signedKl (h*X) 0 q := by
  rw [signedKl,mul_sum]
  apply sum_bij' (fun y _ => root 1 q y) (fun y _ => root 1 q y)
    (fun y hy => (permute hq hy).1) (fun y hy => (permute hq hy).1)
    (fun y hy => twice hq hy) (fun y hy => twice hq hy)
  intro y hy
  have he : root X q y = X*root 1 q y := by simp [root,hq]
  simp [freqTerm,he,mul_assoc]

theorem row_cost (f : Frame H i d) (a : Room H) (hs : Divs H) (hq : q ∈ block (Qs d).n)
    (h : ℤ) :
    ‖square (Qs d) (M H i) (cell H i hw X κ) X h q‖ ≤
    mid H i d^2*(10*(M H i).n/(Qs d).n)*‖signedKl (h*X) 0 q‖ := by
  have hu := digits f hq
  have hp : 0 < q := by omega
  have ht := (Qs d).pos
  rw [square,const_sum hu.1,norm_mul,norm_mul,norm_pow,norm_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul _ _ (norm_nonneg _) (sq_nonneg _)
  · apply (mul_le_of_le_one_left (by positivity) (shape_le (Qs d) q)).trans
    exact pow_le_pow_left₀ (norm_nonneg _) (center_le f a hs hq) _
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Nat.cast_nonneg _),
    MX49.scaling,norm_mul,Complex.norm_natCast,←div_eq_inv_mul]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (g_le _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg q)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hv : ((Qs d).n:ℝ) ≤ 2*q := by exact_mod_cast hu.2.1
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (M H i).n)]

end MX54
