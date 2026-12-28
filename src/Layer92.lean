import Kernel92
import Parallel92
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX92
open MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {l : ℝ}
def cap (b : Bump) (f : ℍ → ℝ) (z : ℍ) (t : ℝ) (w : ℍ) :=
  (ball37 z t).indicator (fun y => -deriv b t*f y) w

theorem dcont (b : Bump) : Continuous (deriv b) :=
  (ContDiff.deriv' (n:=∞) (by simpa using (b.contDiff (n:=⊤)))).continuous

theorem accumulate (b : Bump) (f : ℍ → ℝ) (z w : ℍ) :
    ∫ t in Ioc (0:ℝ) b.rOut, cap b f z t w = kernel b z w*f w := by
  have v : (fun t => cap b f z t w) =
      (Ioi (u37 z w)).indicator (fun t => -deriv b t*f w) := by
    funext t
    by_cases h : u37 z w < t <;> simp [cap,indicator,ball37,h]
  rw [v,setIntegral_indicator measurableSet_Ioi,show Ioc 0 b.rOut ∩ Ioi (u37 z w) =
    Ioc (u37 z w) b.rOut by
      ext; simp only [mem_inter_iff,mem_Ioc,mem_Ioi]; have := u37pos z w;constructor <;> rintro ⟨a,b⟩ <;> grind,
    kernel_eq,integral_mul_const,integral_neg]
  rcases le_total b.rOut (u37 z w) with e|e
  · rw [Ioc_eq_empty_of_le e,setIntegral_empty,neg_zero,
      b.zero_of_le_dist (by rw [dist_zero_right,Real.norm_of_nonneg (u37pos _ _)];exact e)]
  have d : Differentiable ℝ b := (b.contDiff (n:=⊤)).differentiable (by simp)
  rw [←intervalIntegral.integral_of_le e,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (d x).hasDerivAt) ((dcont b).intervalIntegrable _ _),
    b.zero_of_le_dist (by rw [dist_zero_right,Real.norm_of_nonneg b.rOut_pos.le]),zero_sub,neg_neg]

theorem layers (b : Bump) {f : ℍ → ℝ} (c : Continuous f) (z : ℍ) :
    S b f z = ∫ t in Ioc (0:ℝ) b.rOut, -deriv b t * B37 f z t := by
  have m : Measurable (Function.uncurry (cap b f z)) :=
    (((dcont b).measurable.comp measurable_fst).neg.mul
      (c.measurable.comp measurable_snd)).indicator
        (measurableSet_lt ((u37cont z).measurable.comp measurable_snd) measurable_fst)
  have it : IntegrableOn (fun t => -deriv b t) (Ioc (0:ℝ) b.rOut) :=
    ((dcont b).neg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have iy := (integrable_indicator_iff (ball37meas z _)).mpr (ball37int c z b.rOut_pos)
  have a : Integrable (Function.uncurry (cap b f z))
      ((volume.restrict (Ioc (0:ℝ) b.rOut)).prod (volume : Measure ℍ)) := by
    apply (it.mul_prod iy).mono m.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with x ht
    rcases x with ⟨t,w⟩
    by_cases e : w ∈ ball37 z t
    · have y : w ∈ ball37 z b.rOut := lt_of_lt_of_le e ht.2
      simp [Function.uncurry,cap,e,y]
    simp [Function.uncurry,cap,e]; positivity
  have r (t : ℝ) : (∫ w, cap b f z t w) = -deriv b t * B37 f z t := by
    unfold cap B37
    rw [integral_indicator (ball37meas _ _),integral_const_mul]
  have e := integral_integral_swap a
  simp_rw [r,accumulate] at e
  exact (S_eq b f z).trans e.symm

theorem scalar {f : ℂ → ℝ} {z : ℍ} (h : PDE37 l f) (e : f z≠0) :
    ∃ d : ℝ, 0<d ∧ ∀ b : Bump, b.rOut < d →
    ∀ g : ℂ → ℝ, PDE37 l g → ∀ w : ℍ,
      S b (onH37 g) w = (S b (onH37 f) z/f z)*g w := by
  obtain ⟨d,v,t⟩ := scalar_ball h e
  refine ⟨d,v,fun b hb g a w => ?_⟩
  rw [layers b a.classical.cont,layers b h.classical.cont,div_eq_mul_inv _ (f z),
    ←integral_mul_const,←integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  dsimp only
  rw [t g a w y ⟨hy.1,hy.2.trans_lt hb⟩]
  ring
end MX92
