import Double36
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
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup
open scoped ComplexInnerProductSpace
open Module
variable {R : Ambient33} {m n p q r l k : ℕ} {h : Bool} {F G : Field31} {g b : G33} {f : ℍ → ℂ}

def cap36 (t : ℝ) (f : ℍ → ℂ) (z : ℍ × ℍ) : ℝ :=
  if dist z.2 z.1 < t then ‖f z.1‖^2 else 0

theorem capInt36 (t : ℝ) (u : Continuous f)
    (v : MemLp f 2 (volume.restrict (region33 n))) :
    IntegrableOn (cap36 t f) (region33 n ×ˢ (Set.univ : Set ℍ)) planeSq36 := by
  have meas : Measurable (cap36 t f) :=
    Measurable.ite (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
      ((u.measurable.comp measurable_fst).norm.pow_const _) measurable_const
  rw [IntegrableOn,planeSq36,← Measure.prod_restrict,Measure.restrict_univ]
  apply (integrable_prod_iff meas.aestronglyMeasurable).mpr
  have e (z : ℍ) : (fun w => cap36 t f (z,w)) =
      (Metric.ball z t).indicator (fun _ => ‖f z‖^2) := by
    funext w
    simp only [cap36,Set.indicator,Metric.mem_ball]
  refine ⟨Eventually.of_forall (fun z => ?_),?_⟩
  · rw [e,integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const measure_ball_lt_top.ne
  have s : MemLp f (↑(2:ℕ)) (volume.restrict (region33 n)) := by simpa using v
  let o : ℍ := ⟨Complex.I,by simp⟩
  apply ((s.integrable_norm_pow two_ne_zero).const_mul (volume.real (Metric.ball o t))).congr
  filter_upwards with z
  have eq : (fun w => ‖cap36 t f (z,w)‖) = (fun w => cap36 t f (z,w)) := by
    funext w
    rw [Real.norm_of_nonneg]
    unfold cap36;split <;> positivity
  rw [eq,e,integral_indicator_const _ measurableSet_ball,ballArea36 z o,smul_eq_mul]

theorem capSwap36 (t : ℝ) (u : Continuous f)
    (v : MemLp f 2 (volume.restrict (region33 n))) :
    IntegrableOn (fun z : ℍ × ℍ => cap36 t f z.swap)
      ((Set.univ : Set ℍ) ×ˢ region33 n) planeSq36 := by
  have a := capInt36 t u v
  rw [IntegrableOn,planeSq36,← Measure.prod_restrict] at a ⊢
  exact a.swap

def kernel36 (t : ℝ) (f g : ℍ → ℂ) (z : ℍ × ℍ) : ℂ :=
  if dist z.2 z.1 < t then f z.1 * star (g z.2) else 0
theorem stable36 (v : Autom33 n false k f) : Stable33 n f := by
  intro g hg z
  rw [v g hg];simp [phase33]

theorem kernelInt36 {j : ℍ → ℂ} (sf : Squarefree n) (t : ℝ)
    (u : Continuous f) (v : Continuous j)
    (s : MemLp f 2 (volume.restrict (region33 n)))
    (w : MemLp j 2 (volume.restrict (region33 n))) (aj : Stable33 n j) :
    IntegrableOn (kernel36 t f j) (region33 n ×ˢ (Set.univ : Set ℍ)) planeSq36 := by
  have b := capSwap36 t v w
  rw [(fdRight36 sf).integrableOn_iff (fdLeft36 sf) (by
    intro a z
    change (if dist (a • z.1) (a • z.2) < t then ‖j (a • z.2)‖^2 else 0) = _
    rw [dd36,aj.eff];rfl)] at b
  have meas : Measurable (kernel36 t f j) :=
    Measurable.ite (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
      ((u.measurable.comp measurable_fst).mul ((v.comp continuous_snd).star.measurable)) measurable_const
  apply ((capInt36 t u s).add b).mono' meas.aestronglyMeasurable
  filter_upwards with z
  simp only [kernel36,Pi.add_apply,cap36,Prod.fst_swap,Prod.snd_swap,dist_comm z.1 z.2]
  split
  · rw [norm_mul,norm_star]
    nlinarith [sq_nonneg (‖f z.1‖ - ‖j z.2‖)]
  simp

end Spec

end Estimate
end MX19
