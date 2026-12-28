import EulerFactor42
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
/-- Formula (3.6) for conductor one, before absorbing the Plancherel measure. -/
def principal42 (M : DivAt N) (t : ℝ) (x : ℕ) : ℂ :=
  twist t x * invL42 N t /
    ((Real.sqrt ((N:ℝ)*volume42 N) * Real.sqrt (tildeSq42 N M) : ℝ):ℂ) *
      (Real.sqrt (1/(M.val:ℝ)):ℂ) * divisor42 N M x t

theorem principal_eq42 (sf : Squarefree N) (M : DivAt N) (t : ℝ) (x : ℕ) :
    principal42 M t x = rawLine31 M t x := by
  rw [principal42,denom42 sf M,one_div,Real.sqrt_inv,Complex.ofReal_inv,
    expand42,euler42,rawLine31,eisen,lead,Complex.ofReal_mul,← mul_assoc (twist t x)]
  simp only [div_eq_mul_inv,mul_inv]
  ring

structure Lines42 (N : ℕ) where
  phase : DivAt N → ℝ → ℂ
  unit : ∀ m u, ‖phase m u‖ = 1
  other : DivAt N → ℕ → ℝ → ℕ → ℕ → ℂ

/-- Sum over conductors, the nontrivial characters being grouped before
integration. A common unit phase depends on the line and parameter. -/
def lineSum42 (A : Lines42 N) (h : ℂ → ℂ) (x y : ℕ) (m : DivAt N) (u : ℝ) :=
  ∑ c ∈ channels N m, if c = 1 then
    h u * (A.phase m u * principal42 m u x) *
      star (A.phase m u * principal42 m u y) / (2*π)
    else h u * A.other m c u x y / (2*π)

theorem line_eq42 (sf : Squarefree N) (A : Lines42 N) (h : ℂ → ℂ) (x y : ℕ)
    (m : DivAt N) (u : ℝ) :
    lineSum42 A h x y m u = h u * unitLine N m u x * star (unitLine N m u y) := by
  rw [lineSum42,channels_one sf m,sum_singleton,if_pos rfl,principal_eq42 sf,principal_eq42 sf]
  exact term31 A.unit h m x y u
end Spec
end Estimate
end MX19
