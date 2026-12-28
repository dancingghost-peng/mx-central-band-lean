import Order47
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.RemovableSingularity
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
open scoped ComplexConjugate

theorem meroGerm47 {F B : ℂ → ℂ} (d : Differentiable ℂ F) (b : Meromorphic B)
    (R : ℝ) (h : ∀ z : ℂ, R < z.re → F z = reg47 z * B z) (s : ℂ) :
    ∀ᶠ z in 𝓝[≠] s, F z = reg47 z * B z := by
  let g := fun z => F z - reg47 z * B z
  have dr : Differentiable ℂ reg47 := by unfold reg47; fun_prop
  have m : MeromorphicOn g Set.univ := by
    intro z _
    exact ((d.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt.sub
      (((dr.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt.mul (b z))
  let w : ℂ := ((R+1:ℝ):ℂ)
  have r : R < w.re := by simp [w]
  have hw : meromorphicOrderAt g w = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [nhdsWithin_le_nhds (Complex.continuous_re.continuousAt.preimage_mem_nhds
      (lt_mem_nhds r))] with t ht
    exact sub_eq_zero.mpr (h t ht)
  have hs : meromorphicOrderAt g s = ⊤ := by
    by_contra e
    exact m.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ s) (Set.mem_univ w) e hw
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hs] with t ht
  exact sub_eq_zero.mp (show F t - reg47 t * B t = 0 from ht)

theorem atRegular47 {F B : ℂ → ℂ} (d : Differentiable ℂ F) (b : Meromorphic B)
    (R : ℝ) (h : ∀ z : ℂ, R < z.re → F z = reg47 z * B z) (s : ℂ)
    (c : ContinuousAt B s) : F s = reg47 s * B s := by
  have dr : Continuous reg47 := by unfold reg47; fun_prop
  exact tendsto_nhds_unique_of_eventuallyEq
    ((d.continuous.continuousAt (x := s)).continuousWithinAt (s := {s}ᶜ))
    ((dr.continuousAt.mul c).continuousWithinAt (s := {s}ᶜ)) (meroGerm47 d b R h s)

def lift47 (F : ℂ → ℂ) (z : ℂ) := -dslope (dslope F 0) 1 z

theorem entire47 {F : ℂ → ℂ} (d : Differentiable ℂ F) : Differentiable ℂ (lift47 F) := by
  have t : DifferentiableOn ℂ (dslope F 0) Set.univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr d.differentiableOn
  exact (differentiableOn_univ.mp ((Complex.differentiableOn_dslope
    (c := (1:ℂ)) Filter.univ_mem).mpr t)).neg

theorem fill47 {F : ℂ → ℂ} (a0 : F 0 = 0) (a1 : F 1 = 0) (z : ℂ) :
    F z = reg47 z * lift47 F z := by
  have h (x : ℂ) : x * dslope F 0 x = F x := by
    simpa using sub_smul_dslope_of_zero a0 x
  have t : dslope F 0 1 = 0 := by simpa [a1] using h 1
  have u : (z-1) * dslope (dslope F 0) 1 z = dslope F 0 z :=
    sub_smul_dslope_of_zero t z
  rw [← h,← u,reg47,lift47]
  ring

end Spec
end Estimate
end MX19
