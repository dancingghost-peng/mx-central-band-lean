import Paper26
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
variable {N : ℕ} {sgn : ℤ} {χ : ℝ → ℂ} {ε K B W : ℝ}

/-- Corrected BK §3.1: c | M, c*M | N, using exact divisibility. -/
def channels (N : ℕ) (m : DivAt N) :=
  N.divisors.filter (fun c => c ∣ m.val ∧ c*m.val ∣ N)

theorem exact_conductor (sf : Squarefree N) {m c : ℕ} (h : c ∣ m) (e : c*m ∣ N) :
    c = 1 := Nat.isUnit_iff.mp (sf c ((mul_dvd_mul_left c h).trans e))

theorem channels_one (sf : Squarefree N) (m : DivAt N) : channels N m = {1} := by
  ext c
  rw [channels,mem_filter,mem_singleton]
  refine ⟨fun h => exact_conductor sf h.2.1 h.2.2,?_⟩
  rintro rfl
  exact ⟨Nat.mem_divisors.mpr ⟨one_dvd _,(Nat.mem_divisors.mp m.property).2⟩,
    one_dvd _,by simpa using Nat.dvd_of_mem_divisors m.property⟩

theorem phase_drop (w a x y : ℂ) (h : ‖w‖ = 1) :
    a * (w*x) * star (w*y) = a*x*star y := by
  have hw : w * star w = 1 := by
    rw [Complex.star_def,Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq,h]
  rw [star_mul']
  linear_combination a*x*star y*hw

/-- At each conductor, 'grouped' denotes the sum over primitive
characters of that conductor, with measure density included. -/
structure Corrected (a : Library N ε K B W) (sgn : ℤ) (χ : ℝ → ℂ) where
  sign : sgn = 1 ∨ sgn = -1
  absent : sgn = -1 → ∀ i : Disc N, i.2.2 = true → (a.level i).d.f.I = ∅
  grouped : ℕ → DivAt N → ℝ → ℕ → ℕ → ℝ → ℂ
  phase : DivAt N → ℝ → ℂ
  unit : ∀ m u, ‖phase m u‖ = 1
  trivial : ∀ t x y, 0 < x → 0 < y → ∀ m u, grouped 1 m t x y u =
    transformE χ sgn t u * (phase m u * unitLine N m u x) *
      star (phase m u * unitLine N m u y)
  meas : ∀ t x y, 0 < x → 0 < y → ∀ m, AEStronglyMeasurable (grouped 1 m t x y) volume
  formula : ∀ t x y, 0 < x → 0 < y →
    geometricSide N (klSigned sgn) (shiftTest χ t) x y =
      (∑' i : Disc N, a.discrete χ sgn t x y i) +
      ∑ m : DivAt N, ∑ c ∈ channels N m, ∫ u, grouped c m t x y u

namespace Corrected
variable {a : Library N ε K B W} (d : Corrected a sgn χ)
theorem line_eq (t : ℝ) (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (m : DivAt N) :
    d.grouped 1 m t x y = densityLine N χ sgn t x y m := by
  funext u
  rw [d.trivial t x y hx hy,phase_drop _ _ _ _ (d.unit m u)]
  rfl

include d in
theorem inverse (sf : Squarefree N) : InverseBK a sgn χ := by
  refine ⟨d.sign,d.absent,?_,?_⟩
  · intro t x y hx hy m
    rw [← d.line_eq t x y hx hy m]
    exact d.meas t x y hx hy m
  · intro t x y hx hy
    rw [d.formula t x y hx hy]
    congr 1
    apply sum_congr rfl
    intro m _
    rw [channels_one sf m,sum_singleton,d.line_eq t x y hx hy]
end Corrected
end Spec

end Estimate
end MX19
