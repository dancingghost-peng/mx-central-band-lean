import Cool28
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
open scoped Interval
def down (a : ℝ) := {z : ℂ | z.im ∈ Set.Icc (-a) 0}
def innerD (a : ℝ) := {z : ℂ | z.im ∈ Set.Ioo (-a) 0}
def side28 (a : ℝ) (f : ℂ → ℂ) (u : ℝ) := ∫ y in (0:ℝ)..-a, f (u+y*Complex.I)
theorem contour {T a : ℝ} (hT : 1 ≤ T) (ha : 0 ≤ a) (hu : a ≤ 10)
    (F : ℂ → ℂ) (hc : ContinuousOn F (down a)) (hd : DifferentiableOn ℂ F (innerD a))
    (hg : Slow Complex.re (down a) F) :
    Integrable (fun v : ℝ => F v * baseW T v) ∧
    (∫ v : ℝ, F v * baseW T v) =
    ∫ v : ℝ, F (v-a*Complex.I) * baseW T (v-a*Complex.I) := by
  let f := fun z => F z * baseW T z
  have z : ∀ w ∈ down a, zone w := by
    intro w hw;rcases hw with ⟨l,r⟩;apply abs_le.mpr;constructor <;> linarith
  have d : DifferentiableOn ℂ (baseW T) (down a) :=
    fun w hw => (base_diff (z w hw) _).differentiableWithinAt
  have c : ContinuousOn f (down a) := hc.mul d.continuousOn
  have h : DifferentiableOn ℂ f (innerD a) := hd.mul (d.mono fun _ e => Set.Ioo_subset_Icc_self e)
  obtain ⟨C,hC,b⟩ := cool (g:=id) hT z (fun _ _ => rfl) hg
  have hi (y : ℝ) (hy : y ∈ Set.Icc (-a) 0) : Integrable (MX18.row f y) := by
    have cc : Continuous (MX18.row f y) := by
      apply c.comp_continuous (f:=fun t : ℝ => (t:ℂ)+y*Complex.I) (by fun_prop)
      intro t;simpa [down] using hy
    apply (fading_int.const_mul C).mono' cc.aestronglyMeasurable
    filter_upwards with t
    simpa [MX18.row,f] using b (t+y*Complex.I) (by simpa [down] using hy)
  have v (s : ℝ) (hs : |s|=1) :
      Tendsto (fun n : ℕ => side28 a f (s*n)) atTop (𝓝 0) := by
    have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
    apply squeeze_zero_norm (a:=fun n : ℕ => C*Real.exp (-↑n)*a) _ (by simpa using ht.mul_const a)
    intro n
    have hy := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=-a) (f:=fun y : ℝ => f (↑(s*n:ℝ)+y*Complex.I))
      (C:=C*Real.exp (-(n:ℝ))) (by
        intro y hy
        rw [Set.uIoc_of_ge (neg_nonpos.mpr ha)] at hy
        have he := b (↑(s*n:ℝ)+y*Complex.I) (by simpa [down] using Set.Ioc_subset_Icc_self hy)
        simpa [f,fading,abs_mul,hs] using he)
    simpa [side28,abs_of_nonneg ha] using hy
  have h0 := hi 0 ⟨neg_nonpos.mpr ha,le_rfl⟩
  have hl := hi (-a) ⟨le_rfl,neg_nonpos.mpr ha⟩
  have he (n : ℕ) :
      (∫ x in -(n:ℝ)..n, MX18.row f 0 x) - (∫ x in -(n:ℝ)..n, MX18.row f (-a) x) +
      Complex.I*side28 a f n - Complex.I*side28 a f (-n) = 0 := by
    have ht := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
      (-(n:ℂ)) (n+↑(-a:ℝ)*Complex.I) (by
        apply c.mono
        intro w hw;simpa [down,Set.uIcc_of_ge (neg_nonpos.mpr ha)] using hw.2) (by
        apply h.mono
        intro w hw;simpa [innerD,min_eq_right (neg_nonpos.mpr ha),max_eq_left (neg_nonpos.mpr ha)] using hw.2)
    simpa [MX18.row,side28,smul_eq_mul] using ht
  have t (y : ℝ) (h' : Integrable (MX18.row f y)) :=
    intervalIntegral_tendsto_integral h'
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R:=ℝ))) tendsto_natCast_atTop_atTop
  have l := (((t 0 h0).sub (t _ hl)).add ((v 1 (by simp)).const_mul Complex.I)).sub
    ((v (-1) (by simp)).const_mul Complex.I)
  simp only [Function.comp_apply,one_mul,neg_one_mul,he,mul_zero,add_zero,sub_zero] at l
  have eq := sub_eq_zero.mp (tendsto_nhds_unique l tendsto_const_nhds)
  rw [show MX18.row f 0 = fun u : ℝ => f u by funext u;simp [MX18.row] ] at h0
  simpa [MX18.row,f,sub_eq_add_neg] using And.intro h0 eq

end Spec

end Estimate
end MX19
