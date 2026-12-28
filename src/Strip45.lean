import Contour28
import Character45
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
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}

open Module Module.End
open scoped Interval
variable {N b l d : ℕ}

structure ShiftStrip45 (f : ℂ → ℂ) : Prop where
  cont : ContinuousOn f (down 3)
  holo : DifferentiableOn ℂ f (innerD 3)
  first : Integrable (MX18.row f 0)
  last : Integrable (MX18.row f (-3))
  decay : ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝 0) ∧
    ∀ n : ℕ, ∀ t : ℝ, |t| = n → ∀ y : ℝ, y ∈ Set.Icc (-3) 0 →
      ‖f (t+y*Complex.I)‖ ≤ R n

theorem ShiftStrip45.move {f : ℂ → ℂ} (S : ShiftStrip45 f) :
    (∫ t, MX18.row f 0 t) = ∫ t, MX18.row f (-3) t := by
  have c := S.cont
  have h := S.holo
  obtain ⟨R,hR,hb⟩ := S.decay
  have v (s : ℝ) (hs : |s|=1) :
      Tendsto (fun n : ℕ => side28 3 f (s*n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a:=fun n : ℕ => R n * 3) _ (by simpa using hR.mul_const 3)
    intro n
    have hy := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=-3) (f:=fun y : ℝ => f (↑(s*n:ℝ)+y*Complex.I)) (C:=R n) (by
        intro y hy
        rw [Set.uIoc_of_ge (by norm_num : (-3:ℝ) ≤ 0)] at hy
        exact hb n _ (by simp [abs_mul,hs]) _ (Set.Ioc_subset_Icc_self hy))
    simpa [side28] using hy
  have he (n : ℕ) :
      (∫ x in -(n:ℝ)..n, MX18.row f 0 x) - (∫ x in -(n:ℝ)..n, MX18.row f (-(3:ℝ)) x) +
      Complex.I*side28 3 f n - Complex.I*side28 3 f (-n) = 0 := by
    have ht := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
      (-(n:ℂ)) (n+↑(-(3:ℝ))*Complex.I) (by
        apply c.mono
        intro w hw;simpa [down,Set.uIcc_of_ge (by norm_num : -(3:ℝ) ≤ 0)] using hw.2) (by
        apply h.mono
        intro w hw;simpa [innerD,min_eq_right (by norm_num : -(3:ℝ) ≤ 0),max_eq_left (by norm_num : -(3:ℝ) ≤ 0)] using hw.2)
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
