import Attach26
import Mathlib.NumberTheory.LSeries.RiemannZeta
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

variable {N : ℕ} {ε K B W : ℝ}
def recip (t : ℝ) : ℂ :=
  if t = 0 then 0 else (riemannZeta (1 + 2*Complex.I*t))⁻¹ / (Real.sqrt (2*π):ℂ)
def unitLine (N : ℕ) (M : DivAt N) (t : ℝ) := eisen N M t (recip t)
def qNew (i : Disc N) := i.2.1.val.1
def oldM (i : Disc N) := i.2.1.val.2

theorem slots (d : Disc N) :
    0 < qNew d ∧ 0 < N/qNew d ∧ qNew d*(N/qNew d) = N ∧ oldM d ∣ N/qNew d := by
  have hq : qNew d ∈ N.divisors := (mem_product.mp d.2.1.property.1).1
  have hm : oldM d ∈ N.divisors := (mem_product.mp d.2.1.property.1).2
  have h := Nat.pos_of_mem_divisors hq
  have hn := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hm).2
  have hv := Nat.dvd_of_mem_divisors hq
  refine ⟨h,Nat.div_pos (Nat.le_of_dvd hn hv) h, Nat.mul_div_cancel' hv,?_⟩
  exact (Nat.dvd_div_iff_mul_dvd hv).mpr d.2.1.property.2

/-- Real spectral coordinates, grouped by height. true denotes holomorphic. -/
structure Atlas (N : ℕ) (ε K B W : ℝ) where
  cusp : (i : Disc N) → Cusp (qNew i) (N/qNew i) (oldM i) i.1 i.2.2 ε K B W
  h : ℝ → ℝ → ℂ
  zeta : ∀ u, ‖recip u‖ ≤ K/2*(1+|u|)
namespace Atlas
variable (a : Atlas N ε K B W)
def disc (t : ℝ) (i : Disc N) :=
  block (a.cusp i).f (N/qNew i) (oldM i) (a.cusp i).old.xi ((a.cusp i).h t)
def cont (t : ℝ) (M : DivAt N) (u : ℝ) :=
  eisMat (fun n => a.h t u * unitLine N M u n) (unitLine N M u)
def value (t : ℝ) : Spectrum N → ℕ → ℕ → ℂ :=
  Sum.elim (a.disc t) (fun p => a.cont t p.1 p.2)
end Atlas

structure Waves (a : Atlas N ε K B W) (U L E : ℝ) : Prop where
  left : ∀ t i, ∀ k ∈ (a.cusp i).f.I,
    Wave U L E t i.1 ((a.cusp i).h t k)
  right : ∀ t u, Wave U L E t (boxJ u) (a.h t u)

end Spec

end Estimate
end MX19
