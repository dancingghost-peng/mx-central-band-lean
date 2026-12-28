import Hyper45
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
open DirichletCharacter
variable {N b l d : ℕ}

def wave45 (x t : ℝ) := Complex.exp ((t * Real.log x : ℝ) * Complex.I)
theorem waveNorm45 (x t : ℝ) : ‖wave45 x t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The archimedean transform includes the fixed root number and the Mellin
measure. Only shifted lines in the open right half-plane are used. -/
structure Arch45 where
  W : ℝ → ℂ
  H : ℝ → ℝ → ℂ
  int : ∀ σ : ℝ, 0 < σ → Integrable (H σ)
  lines : ∀ σ : ℝ, 0 < σ → ∀ x : ℝ, 0 ≤ x →
    W x = ((x^σ:ℝ):ℂ) * ∫ t : ℝ, H σ t * wave45 x t

def Arch45.cost (A : Arch45) (σ : ℝ) := ∫ t : ℝ, ‖A.H σ t‖
theorem Arch45.nonneg (A : Arch45) (σ : ℝ) : 0 ≤ A.cost σ :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem Arch45.bound (A : Arch45) {σ : ℝ} (u : 0 < σ) {x : ℝ} (v : 0 ≤ x) :
    ‖A.W x‖ ≤ x^σ * A.cost σ := by
  rw [A.lines σ u x v,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg v _)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg v _)
  simpa only [cost,norm_mul,waveNorm45,mul_one] using
    norm_integral_le_integral_norm (fun t : ℝ => A.H σ t * wave45 x t)

def Arch45.atom (A : Arch45) (x t : ℝ) := (x:ℂ)*(A.H 1 t * wave45 x t)
theorem Arch45.atomNorm (A : Arch45) {x : ℝ} (v : 0 ≤ x) (t : ℝ) :
    ‖A.atom x t‖ = x * ‖A.H 1 t‖ := by
  rw [atom,norm_mul,norm_mul,waveNorm45,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg v]

theorem Arch45.atomInt (A : Arch45) {x : ℝ} (v : 0 ≤ x) : Integrable (A.atom x) := by
  have h : AEStronglyMeasurable (wave45 x) (volume : Measure ℝ) :=
    (show Continuous (wave45 x) by unfold wave45; fun_prop).aestronglyMeasurable
  exact ((A.int 1 one_pos).norm.const_mul x).mono'
    (((A.int 1 one_pos).aestronglyMeasurable.mul h).const_mul _)
    (Eventually.of_forall fun t => (A.atomNorm v t).le)

theorem Arch45.atomEq (A : Arch45) {x : ℝ} (v : 0 ≤ x) :
    (∫ t, A.atom x t) = A.W x := by
  rw [A.lines 1 one_pos x v,Real.rpow_one]
  exact integral_const_mul _ _

end Spec
end Estimate
end MX19
