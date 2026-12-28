import Transforms26
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

namespace Spec
variable {q R M H X s P r j : ℕ} {D S : Finset ℕ} {Y Z t ε K B W L E : ℝ}
variable {g : Test} {v w : ℕ → ℂ}

variable {N : ℕ} {hol : Bool} {sgn : ℤ} {χ : ℝ → ℂ}

/-- Same newvector shell at every old index. -/
structure Level (q j : ℕ) (hol : Bool) (ε K B W : ℝ) where
  d : Basis q j hol K ε
  parity : ℕ → ℝ
  sign : ∀ i ∈ d.f.I, parity i = 1 ∨ parity i = -1
  weil : ∀ x c : ℕ, 0 < x → 0 < c → q ∣ c →
    ‖classic q x x c‖ ≤ W * c.divisors.card * Real.sqrt c * Real.sqrt (c.gcd x : ℝ)
  forward : hol = false → ForwardBK d.f d.ν (4*2^j)
  mellin : ℂ → ℂ
  smooth : ContDiff ℝ ∞ (logKernel (4*2^j))
  mg : MellinData (logKernel (4*2^j)) mellin (B*((2:ℝ)^j)^184)

def Level.kernel (a : Level q j hol ε K B W) (e : hol = false) :
    Kernel a.d.f (4*2^j) where
  ν := a.d.ν
  pos := (a.forward e).symm a.mg
  m := a.mellin
  C := B*((2:ℝ)^j)^184
  ht := by have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j); linarith
  bound i hi := by
    have h := a.d.params _ (a.d.inc hi)
    simpa only [e,Bool.false_eq_true,if_false] using h
  sm := a.smooth
  mg := a.mg

theorem q_dvd (i : Disc N) : qNew i ∣ N :=
  (Nat.mem_divisors.mp (mem_product.mp i.2.1.property.1).1).1

structure Library (N : ℕ) (ε K B W : ℝ) where
  hk : 0 ≤ K
  he : 0 < ε
  atLevel : ∀ q : ℕ, q ∣ N → ∀ j hol, Level q j hol ε K B W
  old : ∀ i : Disc N,
    BM (atLevel (qNew i) (q_dvd i) i.1 i.2.2).d.f (oldM i) (price K ε (oldM i))
  zeta : ∀ u, ‖recip u‖ ≤ K/2*(1+|u|)

namespace Library
variable (a : Library N ε K B W)
def level (i : Disc N) := a.atLevel (qNew i) (q_dvd i) i.1 i.2.2
def discTest (χ : ℝ → ℂ) (sgn : ℤ) (i : Disc N) (t : ℝ) (k : ℕ) :=
  transformD χ sgn i.2.2 ((a.level i).d.k k) ((a.level i).d.ν k) ((a.level i).parity k) t

def toAtlas (χ : ℝ → ℂ) (sgn : ℤ) : Atlas N ε K B W where
  cusp i := {
    f := (a.level i).d.f
    old := (a.old i).old _ (by have := a.hk;unfold price;positivity)
    bound := (a.level i).d.bound
    ls := (a.level i).d.sieve a.hk a.he
    weil := (a.level i).weil
    raw := (a.level i).kernel
    cost := fun _ => le_rfl
    h := a.discTest χ sgn i }
  h := transformE χ sgn
  zeta := a.zeta
end Library

end Spec

end Estimate
end MX19
