import Sieve42
import Tests42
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
/- Relabelled coefficients for the two signs of the first index. -/
variable {B : Surface31 N h}
def twistSign42 (B : Surface31 N h) (sg : ℤ) (i : ℕ) : ℂ :=
  if sg=1 then 1 else if B.odd i then -1 else 1

def discrete42 (b : Columns42 B) (sg : ℤ) (x y i : ℕ) :=
  (twistSign42 B sg i * b.bk i x) * star (b.bk i y)

theorem discrete_eq42 (b : Columns42 B) (hi : B.live i)
    (hx : 0 < x) (hy : 0 < y) (sg : ℤ) :
    discrete42 b sg x y i =
       twistSign42 B sg i * B.modes.rho i x * star (B.modes.rho i y) := by
  rw [discrete42,b.readBK hi hx,b.readBK hi hy]
  exact phase_drop _ _ _ _ (b.uw i)

theorem forward_eq42 {B : Surface31 N false} (b : Columns42 B)
    (h : ℂ → ℂ) (hx : 0 < x) (hy : 0 < y) (i : ℕ) :
    (if B.live i then h (order (B.ν i)) * discrete42 b 1 x y i else 0) =
      h (order (B.modes.e i)) * (B.modes.rho i x * star (B.modes.rho i y)) := by
  by_cases v : B.live i
  · rw [if_pos v,discrete_eq42 b v hx hy,twistSign42,if_pos rfl,one_mul,
       Modes31.e,if_pos (show B.modes.live i from v)]
    rfl
  have w : ¬ B.modes.live i := v
  simp [v,Modes31.rho,w]

def kernel42 (B : Surface31 N h) (sg : ℤ) (i : ℕ) :=
  if h then holKernel (B.k i) else waveKernel sg (order (B.ν i))

theorem inverse_eq42 (b : Columns42 B) (hi : B.live i)
    (allowed : h = false ∨ sg=1) (hx : 0 < x) (hy : 0 < y) (H : ℝ → ℂ) :
    mell42 H (kernel42 B sg i) * discrete42 b sg x y i =
      transformD H sg h (B.modes.k i) (B.modes.ν i)
        (if B.modes.odd i then -1 else 1) 0 *
        (B.modes.rho i x * star (B.modes.rho i y)) := by
  rw [mell_exp42,discrete_eq42 b hi hx hy,kernel42,twistSign42,transformD]
  cases h
  · change transform H 0 (if false = true then _ else waveKernel sg (order (B.ν i))) * _ =
      (if false = true then _ else (if sg = 1 then 1 else (↑(if B.odd i then -1 else 1 : ℝ):ℂ)) *
        transform H 0 (waveKernel sg (order (B.ν i)))) * _
    simp only [Bool.false_eq_true,if_false,apply_ite Complex.ofReal,Complex.ofReal_neg,Complex.ofReal_one]
    ring
  · have e : sg=1 := allowed.resolve_left (by decide)
    simp only [e,if_true,one_mul]
    rfl
end Spec
end Estimate
end MX19
