import Band46
import Slide46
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
variable {α β : ℝ} {L : ℂ → ℂ}

theorem edgeInt46 (W : Window46 w) (h : Analytic46 L α β) (x : ℝ)
    {y : ℝ} (hy : y ∈ Set.Icc (α-β) 0) :
    Integrable (MX18.row (edge46 w L x β) y) := by
  obtain ⟨D,_,v⟩ := edgeDecay46 W h x
  have c : Continuous (MX18.row (edge46 w L x β) y) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have z := edgeDiff46 W h x (t+y*Complex.I) (by simpa using hy)
    exact z.continuousAt.comp (f:=fun u : ℝ => (u:ℂ)+y*Complex.I) (by fun_prop)
  refine (integrable_inv_one_add_sq.const_mul D).mono' c.aestronglyMeasurable ?_
  filter_upwards with t
  simpa [MX18.row] using v (t+y*Complex.I) (by simpa using hy)

theorem edgeSlide46 (W : Window46 w) (h : Analytic46 L α β) (x : ℝ)
    (le : α ≤ β) : Slide46 (β-α) (edge46 w L x β) := by
  have d : -(β-α) = α-β := by ring
  have g (z : ℂ) (hz : z ∈ down (β-α)) :=
    edgeDiff46 W h x z (by rw [← d];exact hz)
  refine ⟨fun z hz => (g z hz).continuousAt.continuousWithinAt,
    fun z hz => (g z (Set.Ioo_subset_Icc_self hz)).differentiableWithinAt,
    edgeInt46 W h x ⟨by linarith,le_rfl⟩,edgeInt46 W h x ⟨d.ge,by linarith⟩,?_⟩
  obtain ⟨D,_,u⟩ := edgeDecay46 W h x
  refine ⟨fun n => D*(1+(n:ℝ)^2)⁻¹,?_,?_⟩
  · have v := (tendsto_pow_atTop (α:=ℝ) (n:=2) (by decide)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left atTop 1 v)).const_mul D
  intro n t ht y hy
  rw [d] at hy
  simpa [← ht] using u (t+y*Complex.I) (by simpa using hy)

theorem strip46 (W : Window46 w) (h : Analytic46 L (-1) 2) (x : ℝ) :
    ShiftStrip45 (edge46 w L x 2) := by
  have a := edgeSlide46 W h x (by norm_num)
  rw [show (2:ℝ)-(-1)=3 by norm_num] at a
  exact ⟨a.cont,a.holo,a.first,a.last,a.decay⟩

end Spec
end Estimate
end MX19
