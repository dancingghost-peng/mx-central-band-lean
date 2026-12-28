import Discrete26
import Line26
import Panels26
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

variable {N : ℕ} {U : ℝ} {a : Atlas N ε K B W} {b : Budget H U L} {he : 0 ≤ E}

/-- One instance of BK (3.19) per pair of positive indices, with
the test specified for every real Mellin parameter. -/
structure Reverse (a : Atlas N ε K B W) (sgn : ℤ) (cutoff : ℝ → ℂ) : Prop where
  sign : sgn = 1 ∨ sgn = -1
  absent : sgn = -1 → ∀ i : Disc N, i.2.2 = true → (a.cusp i).f.I = ∅
  first : ∀ i : Disc N, ∀ k ∈ (a.cusp i).f.I, (a.cusp i).f.eig k 1 = 1
  meas : ∀ t m x y, 0 < x → 0 < y →
    AEStronglyMeasurable (fun u => a.cont t m u x y) volume
  bk319 : ∀ t x y, 0 < x → 0 < y →
    geometricSide N (klSigned sgn) (shiftTest cutoff t) x y =
      integralBK (fun i => a.disc t i x y) (fun m u => a.cont t m u x y)

variable {sgn : ℤ} {cutoff : ℝ → ℂ}
set_option maxRecDepth 12000 in
theorem disc_sum (h : Reverse a sgn cutoff) (waves : Waves a U L E)
    (b : Budget H U L) (he : 0 ≤ E) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (t : ℝ) : Summable fun i => ‖a.disc t i x y‖ := by
  let C (p : PairAt N × Bool) := localPay p.1.val.1 (N/p.1.val.1) p.1.val.2 x y p.2 K ε
    ((b.plan E he).top t)
  apply summable_cols _ C
  intro j p
  exact fixed_entry (a.cusp (j,p)) hx hy (h.first _) (top_nn _ _)
    (fun i hi => (b.osc he (waves.left t (j,p) i hi)).decay)

theorem assemble (h : Reverse a sgn cutoff) (waves : Waves a U L E)
    (b : Budget H U L) (he : 0 ≤ E) (hk : 0 ≤ K)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    Integrable (fun i => a.value t i x y) (spectrum N) ∧
      geometricSide N (klSigned sgn) (shiftTest cutoff t) x y =
      ∫ i, a.value t i x y ∂spectrum N := by
  have ht := integral_spectrum (N:=N) (fun i => a.value t i x y)
    (disc_sum h waves b he hx hy t)
    (fun m => integrable_cont waves b he hk m hx hy (h.meas t m x y hx hy))
  exact ⟨ht.1,(h.bk319 t x y hx hy).trans ht.2.symm⟩

end Spec

end Estimate
end MX19
