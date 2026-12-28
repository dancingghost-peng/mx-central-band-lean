import Density42
import Pair42
import Aux42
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
/-- Actual geometric series. Keep the modulus, the two integer indices,
the sign on the FIRST index, and the argument without an extra 4π. -/
def GeomSum42 (N : ℕ) (sg : ℤ) (H : ℝ → ℂ) (x y : ℕ) (z : ℂ) : Prop :=
  HasSum (fun c : ℕ => if 0 < c ∧ N ∣ c then
    klSigned sg x y c / (c:ℂ) * H (Real.sqrt ((x:ℝ)*y)/c) else 0) z

theorem GeomSum42.eval {z : ℂ} (a : GeomSum42 N sg H₀ x y z) :
    geometricSide N (klSigned sg) H₀ x y = z := HasSum.tsum_eq a

def BK314_42 {B : Surface31 N false} (b : Columns42 B) (A : Lines42 N) : Prop :=
  ∀ h : ℂ → ℂ, Spectral42 h → ∀ x y : ℕ, 0 < x → 0 < y →
    ∃ z : ℂ, GeomSum42 N 1 (positiveJ42 h) x y z ∧
      (∑' i, if B.live i then h (order (B.ν i)) * discrete42 b 1 x y i else 0) +
        cont42 A h x y = (if x=y then ∫ u, mu31 h u else 0) + z

abbrev Roster42 (s : Seeds32) (N : ℕ) (sg : ℤ) :=
  {v : Bool × ℕ // s.live32 N v.1 v.2 ∧ (v.1=false ∨ sg=1)}

def BK319_42 (s : Seeds32) (N : ℕ) (sg : ℤ)
    (b : ∀ h, Columns42 (s.basis32 N h)) (A : Lines42 N) : Prop :=
  ∀ H : ℝ → ℂ, Geometric42 H → ∀ x y : ℕ, 0 < x → 0 < y →
    ∃ z : ℂ, GeomSum42 N sg H x y z ∧
      (∑' v : Roster42 s N sg, mell42 H (kernel42 (s.basis32 N v.val.1) sg v.val.2) *
         discrete42 (b v.val.1) sg x y v.val.2) +
      cont42 A (fun u => mell42 H (waveKernel sg u)) x y = z

/-- External ordinary theorems, with separately quantified representatives.
Only the large sieve needs a constant uniform in the level. -/
structure References42 : Prop where
  drappeau : ∀ α : ℝ, 0 < α → ∃ C : ℝ, ∀ s : Seeds32, Ready42 s →
    ∀ N, Squarefree N → ∀ h, ∃ a : Columns42 (s.basis32 N h), Dr42 a C α
  forward : ∀ s : Seeds32, Ready42 s → ∀ N, Squarefree N →
    ∃ b : Columns42 (s.basis32 N false), ∃ A : Lines42 N, BK314_42 b A
  backward : ∀ s : Seeds32, Ready42 s → ∀ N, Squarefree N →
    ∀ sg, sg=1 ∨ sg= -1 →
      ∃ b : ∀ h, Columns42 (s.basis32 N h), ∃ A : Lines42 N, BK319_42 s N sg b A
  weil : Weil42
  zeta : LogZeta42
end Spec
end Estimate
end MX19
