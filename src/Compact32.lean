import Sum32
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open scoped Topology
/-- For an arbitrary individual log-compact test a dummy large parameter
can be chosen after the test. No uniform estimate is inferred from this choice. -/
theorem test32 {χ : ℝ → ℂ} (p : Test) (hc : ∀ x, χ (Real.exp x) = p.f x) :
    ∃ H : ℕ, ∃ C : ℝ, Budget H (slack 1 H) (spread 1 0 H) ∧
      Nonempty (Prepared p χ (delta 1) C (slack 1 H) (spread 1 0 H) 2) := by
  obtain ⟨C,hC,hr⟩ := uniform_ratio (delta_pos (show (0:ℝ)<1 by norm_num))
  have hcp : 0 ≤ maxPrice C := le_max_of_le_left (by positivity)
  obtain ⟨D,hD⟩ := p.cp.exists_bound_of_continuousOn
    (f:=fun x => Real.exp (-2*x)) (by fun_prop)
  obtain ⟨L,hL⟩ := p.cp.exists_bound_of_continuousOn
    (f:=fun x => 4*π*Real.exp x) (by fun_prop)
  obtain ⟨H,⟨hH,h₁,h₂⟩,g⟩ := ((ready (show (0:ℝ) < 1 by norm_num)
    (le_refl 0) L).and (prepared (show (0:ℝ) < 1 by norm_num) hcp (le_max_left 1 D) p)).exists
  have fit : Fit p H 1 (max 1 D) 1 := by
    refine ⟨zero_le_one,one_le_pow₀ hH,?_,?_⟩
    · intro x hx
      rw [mul_one]
      exact ((Real.le_norm_self _).trans (hD x hx)).trans (le_max_right ..)
    · exact fun x hx => ((Real.le_norm_self _).trans (hL x hx)).trans h₁
  have w := g fit ⟨0,fun x => by simp⟩
  rw [Real.one_rpow,one_add_one_eq_two] at w
  exact ⟨H,C,h₂,⟨delta_pos zero_lt_one,min_le_left ..,hC,hr,w,hc,bk313_30.feed zero_lt_one⟩⟩

variable {χ : ℝ → ℂ} {sg : ℤ}
theorem transform32 (p : Test) (hc : ∀ x, χ (Real.exp x) = p.f x)
    (hs : sg=1 ∨ sg= -1) (t : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ (hol : Bool) (k : ℕ) (ν par : ℝ), (if hol then 2 ≤ k ∧ Even k else -(7/64)^2 ≤ ν) → |par| ≤ 1 →
        ‖transformD χ sg hol k ν par t‖ * ((2:ℝ)^indexD hol k ν)^2 ≤ A*(1/4:ℝ)^indexD hol k ν) ∧
      ∀ u, ‖transformE χ sg t u‖ * ((2:ℝ)^boxJ u)^2 ≤ A*(1/4:ℝ)^boxJ u := by
  obtain ⟨H,C,b,⟨a⟩⟩ := test32 p hc
  have hp := top_nn (b.plan 2 (by norm_num)) t
  have aux {j : ℕ} {z : ℂ} (w : Wave (slack 1 H) (spread 1 0 H) 2 t j z) :
      ‖z‖ * ((2:ℝ)^j)^2 ≤ (b.plan 2 (by norm_num)).top t * (1/4:ℝ)^j := by
    rw [sq,← mul_assoc]
    apply le_trans _ (high j hp)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (b.osc (by norm_num) w).decay (by positivity)) (by positivity)
  refine ⟨_,hp,?_,fun u => aux (a.line hs t u)⟩
  intro hol k ν par hv hpar
  apply aux
  unfold transformD indexD
  cases hol
  · simp only [Bool.false_eq_true,if_false] at hv ⊢
    apply a.maass hs _ _ _ (imaginary hv) _ (order_height _)
    split
    · simp
    · simpa using hpar
  · simp only [if_true] at hv ⊢
    exact a.holo hv.1 hv.2 t (.inr (weight_height hv.1))
end Spec

end Estimate
end MX19
