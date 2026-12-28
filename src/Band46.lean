import Inverse46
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
def region46 (α β : ℝ) := {s : ℂ | s.re ∈ Set.Icc α β}

structure Analytic46 (L : ℂ → ℂ) (α β : ℝ) : Prop where
  hol : ∀ s ∈ region46 α β, DifferentiableAt ℂ L s
  growth : growth46 (region46 α β) L

theorem abscRe46 (σ : ℝ) (z : ℂ) : (absc46 σ z).re = σ + z.im := by
  simp [absc46,sub_eq_add_neg]

theorem abscIm46 (σ : ℝ) (z : ℂ) : (absc46 σ z).im = -z.re := by simp [absc46]

variable {α β : ℝ} {L : ℂ → ℂ}
theorem edgeDiff46 (W : Window46 w) (h : Analytic46 L α β) (x : ℝ)
    (z : ℂ) (hz : z.im ∈ Set.Icc (α-β) 0) :
    DifferentiableAt ℂ (edge46 w L x β) z := by
  have g : absc46 β z ∈ region46 α β := by
    simp only [region46,Set.mem_ofPred_eq,Set.mem_Icc,abscRe46]
    constructor <;> linarith [hz.1,hz.2]
  have a : DifferentiableAt ℂ (absc46 β) z := by unfold absc46; fun_prop
  have f := ((W.mellin _).2.mul (h.hol _ g)).comp z a
  exact (f.const_mul norm46).mul ((monDiff46 x _).comp z a)

theorem edgeDecay46 (W : Window46 w) (h : Analytic46 L α β) (x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.im ∈ Set.Icc (α-β) 0 →
      ‖edge46 w L x β z‖ ≤ C * (1+z.re^2)⁻¹ := by
  let r := |α|+|β|
  have d (s : ℂ) (e : s ∈ region46 α β) : |s.re| ≤ r := by
    unfold r
    exact abs_le.mpr ⟨by linarith [e.1,neg_le_abs α,abs_nonneg β],
      by linarith [e.2,le_abs_self β,abs_nonneg α]⟩
  obtain ⟨D,hD,u⟩ := decrease46 W h.growth (by unfold r; positivity) d
  refine ⟨‖norm46‖*D*Real.exp (r*|Real.log x|),by positivity,fun z hz => ?_⟩
  have v : absc46 β z ∈ region46 α β := by
    simp only [region46,Set.mem_ofPred_eq,Set.mem_Icc,abscRe46]
    constructor <;> linarith [hz.1,hz.2]
  have t := u _ v
  rw [abscIm46,neg_sq] at t
  have b : ‖mon46 x (absc46 β z)‖ ≤ Real.exp (r*|Real.log x|) := by
    rw [monNorm46,Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (d _ v) (abs_nonneg _)
  rw [edge46,norm_mul,norm_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left t (norm_nonneg _)) b (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end Spec
end Estimate
end MX19
