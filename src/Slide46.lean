import Twist45
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
open DirichletCharacter
open scoped Real
variable {q m N b : ℕ} {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
open scoped Interval
structure Slide46 (d : ℝ) (f : ℂ → ℂ) : Prop where
  cont : ContinuousOn f (down d)
  holo : DifferentiableOn ℂ f (innerD d)
  first : Integrable (MX18.row f 0)
  last : Integrable (MX18.row f (-d))
  decay : ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝 0) ∧
    ∀ n : ℕ, ∀ t : ℝ, |t| = n → ∀ y : ℝ, y ∈ Set.Icc (-d) 0 →
      ‖f (t+y*Complex.I)‖ ≤ R n

theorem Slide46.move {d : ℝ} (hd : 0 ≤ d) {f : ℂ → ℂ} (S : Slide46 d f) :
    (∫ t, MX18.row f 0 t) = ∫ t, MX18.row f (-d) t := by
  have c := S.cont
  have h := S.holo
  obtain ⟨R,hR,hb⟩ := S.decay
  have v (s : ℝ) (hs : |s|=1) :
      Tendsto (fun n : ℕ => side28 d f (s*n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a:=fun n : ℕ => R n * d) _ (by simpa using hR.mul_const d)
    intro n
    have hy := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=-d) (f:=fun y : ℝ => f (↑(s*n:ℝ)+y*Complex.I)) (C:=R n) (by
        intro y hy
        rw [Set.uIoc_of_ge (by linarith : (-d:ℝ) ≤ 0)] at hy
        exact hb n _ (by simp [abs_mul,hs]) _ (Set.Ioc_subset_Icc_self hy))
    simpa [side28,abs_of_nonneg hd] using hy
  have he (n : ℕ) :
      (∫ x in -(n:ℝ)..n, MX18.row f 0 x) - (∫ x in -(n:ℝ)..n, MX18.row f (-(d:ℝ)) x) +
      Complex.I*side28 d f n - Complex.I*side28 d f (-n) = 0 := by
    have ht := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
      (-(n:ℂ)) (n+↑(-(d:ℝ))*Complex.I) (by
        apply c.mono
        intro w hw;simpa [down,Set.uIcc_of_ge (by linarith : -(d:ℝ) ≤ 0)] using hw.2) (by
        apply h.mono
        intro w hw;simpa [innerD,min_eq_right (by linarith : -(d:ℝ) ≤ 0),max_eq_left (by linarith : -(d:ℝ) ≤ 0)] using hw.2)
    simpa [MX18.row,side28,smul_eq_mul] using ht

  have t (y : ℝ) (h' : Integrable (MX18.row f y)) :=
    intervalIntegral_tendsto_integral h'
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R:=ℝ))) tendsto_natCast_atTop_atTop
  have l := (((t 0 S.first).sub (t _ S.last)).add ((v 1 (by simp)).const_mul Complex.I)).sub
    ((v (-1) (by simp)).const_mul Complex.I)
  simp only [Function.comp_apply,one_mul,neg_one_mul,he,mul_zero,add_zero,sub_zero] at l
  exact sub_eq_zero.mp (tendsto_nhds_unique l tendsto_const_nhds)

end Spec
end Estimate
end MX19
