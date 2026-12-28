import Channels42
import Measure42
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
open scoped NNReal
variable {N x y c : ℕ} {sg : ℤ} {s : Seeds32} {ν : ℝ} {H₀ : ℝ → ℂ}
open MX18 MX
def cont42 (A : Lines42 N) (h : ℂ → ℂ) (x y : ℕ) :=
  ∑ m : DivAt N, ∫ u : ℝ, lineSum42 A h x y m u

theorem direct_line42 (sf : Squarefree N) (A : Lines42 N) (h : ℂ → ℂ) (x y : ℕ) :
    cont42 A h x y =
      ∑ m : DivAt N, ∫ u : ℝ, h u * unitLine N m u x * star (unitLine N m u y) := by
  simp_rw [cont42,line_eq42 sf]

theorem reverse_line42 (sf : Squarefree N) (A : Lines42 N) (H : ℝ → ℂ)
    (sg : ℤ) (x y : ℕ) :
    cont42 A (fun z => mell42 H (waveKernel sg z)) x y =
      ∑ m : DivAt N, ∫ u : ℝ, densityLine N H sg 0 x y m u := by
  simp_rw [direct_line42 sf,mell_exp42,densityLine,transformE]

/-- The two entries are computed in the same orthonormal basis in each
finite spectral subspace. No triangle inequality over the block. -/
theorem rotate42 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (U : κ → ι → ℂ) (orth : ∀ i j, ∑ k, U k i * star (U k j) = if i=j then 1 else 0)
    (a b : ι → ℂ) :
    ∑ k, (∑ i, U k i * a i) * star (∑ j, U k j * b j) =
      ∑ i, a i * star (b i) := by
  simp only [star_sum,star_mul',sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have c (j : ι) : ∑ k, U k i * a i * (star (U k j) * star (b j)) =
      (if i=j then 1 else 0) * (a i * star (b j)) := by
    rw [← orth i j,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [c]
  simp
end Spec
end Estimate
end MX19
