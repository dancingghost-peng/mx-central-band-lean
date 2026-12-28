import Space43
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
def horo43 (n : ℕ) (f : ℍ → ℂ) (t : ℝ) : ℂ :=
  ∫ x in (0:ℝ)..n, line38 f (Real.exp_pos t) x

theorem continuousHoro43 (n : ℕ) (c : Continuous f) : Continuous (horo43 n f) := by
  let g (t x : ℝ) := line38 f (Real.exp_pos t) x
  have a : Continuous (Function.uncurry g) := by
    change Continuous (f ∘ (fun v : ℝ × ℝ => point38 v.2 (Real.exp_pos v.1)))
    apply c.comp
    apply continuous_induced_rng.mpr
    change Continuous (fun v : ℝ × ℝ => (⟨v.2, Real.exp v.1⟩ : ℂ))
    rw [show (fun v : ℝ × ℝ => (⟨v.2, Real.exp v.1⟩ : ℂ)) =
      (fun v : ℝ × ℝ => (v.2:ℂ) + Real.exp v.1 * Complex.I) by
        funext v;apply Complex.ext <;> simp [-Complex.ofReal_exp]]
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=g) a 0 n

/-- Bounded integration over a single compact box on the quotient.
The period integral at one fixed height need not be continuous in L². -/
def Boxes43 (n : ℕ) : Prop :=
  ∀ b : G33, ∀ t : ℝ, ∃ L : L43 n →L[ℂ] ℂ,
    ∀ f : ℍ → ℂ, Autom33 n false 0 f → Continuous f →
    ∀ x : L43 n, (x : ℍ → ℂ) =ᵐ[area43 n] f →
      L x = ∫ s in (0:ℝ)..t, horo43 n (Slash33 false 0 b f) s

theorem Boxes43.zero {sf : Squarefree n} (p : Boxes43 n) {x : L43 n}
    (hx : x ∈ cuspK43 sf) (a : Autom33 n false 0 f) (c : Continuous f)
    (e : (x : ℍ → ℂ) =ᵐ[area43 n] f) (b : G33) {y : ℝ} (hy : 0 < y) :
    (∫ z in (0:ℝ)..n, line38 (Slash33 false 0 b f) hy z) = 0 := by
  let H := horo43 n (Slash33 false 0 b f)
  have hc : Continuous H := continuousHoro43 n (contSlash38 c false 0 b)
  have z (t : ℝ) : (∫ s in (0:ℝ)..t, H s) = 0 := by
    obtain ⟨L,w⟩ := p b t
    rw [show (∫ s in (0:ℝ)..t, H s) = L x from (w f a c x e).symm]
    have sub : (LinearMap.range (embed43 sf false 0) : Set (L43 n)) ⊆
        {u : L43 n | L u = 0} := by
      rintro _ ⟨v,rfl⟩
      change L (embed43 sf false 0 v) = 0
      have l := atCusps38 v.property.1 v.property.2
      rw [w v.val l.auto l.cont (embed43 sf false 0 v) (square43 sf v).coeFn_toLp]
      have q : horo43 n (Slash33 false 0 b v.val) = fun _ => 0 :=
        funext fun s => l.vanish b (Real.exp_pos s)
      simp [q]
    exact closure_minimal sub (isClosed_eq L.continuous continuous_const) hx
  have d : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, H s) (H (Real.log y)) (Real.log y) :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [show (fun t => ∫ s in (0:ℝ)..t, H s) = (fun _ : ℝ => (0:ℂ)) from funext z] at d
  have w := d.unique (hasDerivAt_const _ (0:ℂ))
  simpa only [H,horo43,line38,point38,Real.exp_log hy] using w

end Spec
end Estimate
end MX19
