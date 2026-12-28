import Mass95
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX95
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n} {l y : ℝ} {f : ℍ → ℂ}
open MX90

open Finset
theorem square_even {q : ℕ} (χ : Char45 q) : (χ^2).Even := by
  unfold DirichletCharacter.Even
  rw [pow_two, MulChar.mul_apply, ← map_mul,neg_mul_neg,one_mul,map_one]

def pairs (d : ℕ) := (univ : Finset (Fin d × Fin d)).filter (fun ij => ij.1 ≤ ij.2)

def inverseArch {d : ℕ} (μ : Fin d → ℂ) (z : ℂ) :=
  ∏ i ∈ pairs d, (Complex.Gammaℝ (z - (μ i.1 + μ i.2)))⁻¹

theorem arch_diff {d : ℕ} (μ : Fin d → ℂ) : Differentiable ℂ (inverseArch μ) := by
  unfold inverseArch
  apply Differentiable.fun_finsetProd
  intro i _
  exact Complex.differentiable_Gammaℝ_inv.comp
    (show Differentiable ℂ (fun z : ℂ => z - (μ i.1 + μ i.2)) by fun_prop)

theorem arch_zero {d : ℕ} (μ : Fin d → ℂ) (i : Fin d) :
    inverseArch μ (μ i + μ i) = 0 := by
  have z : Complex.Gammaℝ 0 = 0 := Complex.Gammaℝ_eq_zero_iff.mpr ⟨0,by simp⟩
  apply Finset.prod_eq_zero (i:=(i,i)) (by simp [pairs])
  simp [z]

/-- Analytic input in the absolute convergence half-plane; conductor factors
can be put into Λ by an everywhere nonvanishing entire multiplier. -/
structure Completion {d : ℕ} (μ : Fin d → ℂ) (L : ℂ → ℂ) where
  Λ : ℂ → ℂ
  holo : Differentiable ℂ L
  entire : Differentiable ℂ Λ
  right : ∀ z : ℂ, 1 < z.re → L z = Λ z * inverseArch μ z

theorem trivial_zero {d : ℕ} {μ : Fin d → ℂ} {L : ℂ → ℂ}
    (u : Completion μ L) (i : Fin d) : L (μ i + μ i) = 0 := by
  have h : Differentiable ℂ (fun z => u.Λ z * inverseArch μ z) := u.entire.mul (arch_diff μ)
  have v : L =ᶠ[𝓝 (2:ℂ)] (fun z => u.Λ z * inverseArch μ z) := by
    filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds
      (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num))] with z hz using u.right z hz
  have r := (u.holo.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (h.differentiableOn.analyticOnNhd isOpen_univ) v
  simp only [r, arch_zero, mul_zero]

def characters (q : ℕ) := (univ : Finset (Char45 q)).filter (fun χ => χ^2 ≠ 1)

def Twists := ∀ q : ℕ, Char45 q → ℂ → ℂ

def first (L : Twists) (Q : ℕ) (β : ℝ) :=
  ∑ q ∈ qs Q, ∑ χ ∈ characters q, L q (χ^2) β

def exponent (d : ℕ) (β : ℝ) : ℝ :=
  1 + (((d:ℝ)*(d+1)/2+1)/2)*(1-β)

def Moment (d : ℕ) (L : Twists) : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℕ in atTop,
      ‖first L Q β - (mass Q : ℂ)‖ ≤ C*(Q:ℝ)^(exponent d β + ε)
end MX95
