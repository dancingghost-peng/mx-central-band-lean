import Source46
import Mathlib.NumberTheory.LSeries.Deriv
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
variable [Fact q.Prime] {χ : Char45 q} {J : List Local46} {G : ℂ → ℂ}
    {δ : Fin m → ℂ} {ψ : AddChar (ZMod q) ℂ}


def right47 : Set ℂ := {s | 1 < s.re}

theorem summable47 (u : absolute44 a) (χ : Char45 q) {s : ℂ} (h : 1 < s.re) :
    LSeriesSummable (coeff46 a χ) s := by
  have e : LSeries.term (coeff46 a χ) s = Lterm46 a χ s := by
    funext i
    by_cases z : i = 0
    · simp [z,Lterm46,MulChar.map_zero]
    have p : 0 < (i:ℝ) := by positivity
    rw [LSeries.term_of_ne_zero z,coeff46,Lterm46,monCpow46 p,Complex.cpow_neg,div_eq_mul_inv]
    push_cast
    rfl
  change Summable (LSeries.term _ _)
  rw [e]
  exact (Labs46 u χ h).of_norm

theorem half47 (u : absolute44 a) (χ : Char45 q) :
    AnalyticOnNhd ℂ (LSeries (coeff46 a χ)) right47 := by
  have op : IsOpen right47 := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ((LSeries_differentiableOn _).mono ?_) op
  intro s hs
  change 1 < s.re at hs
  obtain ⟨x,hx,xt⟩ := exists_between hs
  have hx' : 1 < (x:ℂ).re := by simpa
  exact lt_of_le_of_lt (summable47 u χ hx').abscissaOfAbsConv_le
    (EReal.coe_lt_coe_iff.mpr xt)

theorem identify47 {F : ℂ → ℂ} (u : absolute44 a) (χ : Char45 q)
    (d : DifferentiableOn ℂ F right47) (R : ℝ)
    (h : ∀ s : ℂ, R < s.re → F s = LSeries (coeff46 a χ) s) :
    EqOn F (LSeries (coeff46 a χ)) right47 := by
  have op : IsOpen right47 := isOpen_lt continuous_const Complex.continuous_re
  have co : Convex ℝ right47 := convex_halfSpace_gt Complex.reLm.isLinear 1
  let z : ℂ := ((max 1 R + 1 : ℝ):ℂ)
  have r : R < z.re := by simp only [z,Complex.ofReal_re]; linarith [le_max_right (1:ℝ) R]
  have l : z ∈ right47 := by
    change 1 < z.re
    simp only [z,Complex.ofReal_re]
    linarith [le_max_left (1:ℝ) R]
  refine (d.analyticOnNhd op).eqOn_of_preconnected_of_eventuallyEq (half47 u χ)
    co.isPreconnected l ?_
  filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds r)]
    with s hs
  exact h s hs

theorem conjAbs47 (u : absolute44 a) : absolute44 (fun b => star (a b)) := by
  intro σ h
  simpa using u σ h

theorem glue47 {F V : ℂ → ℂ} (d : Differentiable ℂ F) (e : Differentiable ℂ V)
    (R : ℝ) (h : ∀ s : ℂ, R < s.re → F s = V s) : F = V := by
  let z : ℂ := ((R+1:ℝ):ℂ)
  have r : R < z.re := by simp [z]
  apply (d.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (e.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := z)
  filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds r)]
    with s hs
  exact h s hs

end Spec
end Estimate
end MX19
