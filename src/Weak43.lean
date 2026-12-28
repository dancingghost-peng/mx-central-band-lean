import Operator43
import CuspTail43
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
/-- Classical differential sign used by Drappeau. -/
def PositiveDerivatives43 (l : ℝ) (u : ℂ → ℝ) : Prop :=
  ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ 2 u z ∧
    z.im^2 * (partial37 1 (partial37 1 u) z +
      partial37 Complex.I (partial37 Complex.I u) z) + l * u z = 0

structure Regular43 (n : ℕ) (l : ℝ) (f : ℍ → ℂ) : Prop where
  auto : Autom33 n false 0 f
  cont : Continuous f
  rapid : ∀ a : G33, ∃ C T : ℝ, ∀ z : ℍ, T ≤ z.im →
    ‖Slash33 false 0 a f z‖ ≤ C / z.im^2
  mean : ∀ a : G33, ∀ {y : ℝ} (hy : 0 < y),
    (∫ x in (0:ℝ)..(n:ℝ), line38 (Slash33 false 0 a f) hy x) = 0
  re : PositiveDerivatives43 l (coord37 f Complex.re)
  im : PositiveDerivatives43 l (coord37 f Complex.im)

variable {l : ℝ}
theorem PositiveDerivatives43.pde {u : ℂ → ℝ} (a : PositiveDerivatives43 l u) :
    PDE37 l u := by
  intro z hz
  exact ⟨(a z hz).1,by unfold laplace37; linarith [(a z hz).2]⟩

theorem Regular43.equation (a : Regular43 n l f) : Eigen37 l f :=
  ⟨a.re.pde,a.im.pde⟩

theorem Regular43.atCusps (a : Regular43 n l f) : AtCusps38 n false 0 f where
  auto := a.auto
  cont := a.cont
  hol := by simp
  weight := by simp
  vanish := a.mean
  tail b := by
    obtain ⟨C,T,h⟩ := a.rapid b
    refine ⟨C,max 1 T,fun z hz => ?_⟩
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hz
    have w := (le_div_iff₀ (pow_pos z.im_pos 2)).mp (h z h₂)
    exact (mul_le_mul_of_nonneg_left (by nlinarith : z.im ≤ z.im^2)
      (norm_nonneg _)).trans w

/-- Energy domain and weak regularity. A zero energy vector is constant. -/
structure Energy43 {n : ℕ} (sf : Squarefree n) where
  V : Type
  [normed : NormedAddCommGroup V]
  [scalar : InnerProductSpace ℂ V]
  [complete : CompleteSpace V]
  j : V →L[ℂ] cuspK43 sf
  dense : DenseRange j
  localData : Truncate43 j
  degenerate : ∀ u : V, ‖u‖^2 ≤ ‖j u‖^2 → ∀ f : ℍ → ℂ, Autom33 n false 0 f → Continuous f →
    ((j u).val : ℍ → ℂ) =ᵐ[area43 n] f → ∃ c : ℂ, ∀ z, f z = c
  elliptic : ∀ u : V, ∀ l : ℝ, weak43 j u l →
    ∃ f : ℍ → ℂ, ((j u).val : ℍ → ℂ) =ᵐ[area43 n] f ∧ Regular43 n l f

attribute [instance] Energy43.normed Energy43.scalar Energy43.complete

/-- Archimedean statement only, for a positive automorphic eigenvalue. -/
def Kim43 : Prop :=
  ∀ {n : ℕ}, Squarefree n → ∀ {l : ℝ} {f : ℍ → ℂ},
    Autom33 n false 0 f → MemLp f 2 (area43 n) → Continuous f → f ≠ 0 →
    Eigen37 l f → 0 < l → 975/4096 ≤ l

theorem constantZero43 (sf : Squarefree n) (a : Regular43 n l f)
    (e : ∃ c : ℂ, ∀ z, f z = c) : f = 0 := by
  obtain ⟨c,hc⟩ := e
  have r := a.mean 1 (show (0:ℝ) < 1 by norm_num)
  simp only [line38,Slash33,phase33,Bool.false_eq_true,if_false,hc] at r
  have z : c = 0 := by
    simpa [intervalIntegral.integral_const,Complex.real_smul,sf.ne_zero] using r
  exact funext fun w => (hc w).trans z

end Spec
end Estimate
end MX19
