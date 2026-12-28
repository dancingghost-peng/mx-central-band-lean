import Library26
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

variable {N : ℕ} {sgn : ℤ} {χ : ℝ → ℂ}
namespace Library
variable (a : Library N ε K B W)
def coefficient (i : Disc N) (k n : ℕ) : ℂ :=
  (a.level i).d.f.a k *
    ∑ b ∈ (oldM i).divisors, if b ∣ n then
      ((Real.sqrt (ratio (qNew i) (N/qNew i))*Real.sqrt b:ℝ):ℂ) *
      (a.old i).xi k b * ((a.level i).d.f.eig k (n/b):ℂ) else 0
def discrete (χ : ℝ → ℂ) (sgn : ℤ) (t : ℝ) (x y : ℕ) (i : Disc N) :=
  ∑ k ∈ (a.level i).d.f.I, a.discTest χ sgn i t k *
    (a.coefficient i k x * star (a.coefficient i k y))
theorem coefficient_eq (i : Disc N) (k n : ℕ) :
    fourier (a.level i).d.f (N/qNew i) (oldM i)
      ((a.toAtlas χ sgn).cusp i).old.xi k n = a.coefficient i k n := by
  rw [fourier,coefficient]
  congr 1
  apply sum_congr rfl
  intro d hd
  have hc : 0 ≤ price K ε (oldM i) := by have := a.hk;unfold price;positivity
  have h := bm_factor (R:=N/qNew i) (a.old i) hc k d hd
  unfold oldCoeff at h
  split
  · rw [← h]; rfl
  · rfl

theorem discrete_eq (i : Disc N) (t : ℝ) (x y : ℕ) :
    (a.toAtlas χ sgn).disc t i x y = a.discrete χ sgn t x y i := by
  unfold Atlas.disc block discrete
  apply sum_congr rfl
  intro k _
  exact congrArg (fun z => a.discTest χ sgn i t k * z)
    (congrArg₂ (· * ·) (a.coefficient_eq (χ:=χ) (sgn:=sgn) i k x)
      (congrArg star (a.coefficient_eq (χ:=χ) (sgn:=sgn) i k y)))
end Library

def densityLine (N : ℕ) (χ : ℝ → ℂ) (sgn : ℤ) (t : ℝ) (x y : ℕ)
    (m : DivAt N) (u : ℝ) :=
  transformE χ sgn t u * unitLine N m u x * star (unitLine N m u y)

structure InverseBK (a : Library N ε K B W) (sgn : ℤ) (χ : ℝ → ℂ) : Prop where
  sign : sgn = 1 ∨ sgn = -1
  absent : sgn = -1 → ∀ i : Disc N, i.2.2 = true → (a.level i).d.f.I = ∅
  meas : ∀ t x y, 0 < x → 0 < y → ∀ m : DivAt N,
    AEStronglyMeasurable (densityLine N χ sgn t x y m) volume
  formula : ∀ t x y, 0 < x → 0 < y →
    geometricSide N (klSigned sgn) (shiftTest χ t) x y =
      (∑' i : Disc N, a.discrete χ sgn t x y i) +
      ∑ m : DivAt N, ∫ u, densityLine N χ sgn t x y m u

theorem InverseBK.reverse {a : Library N ε K B W} (h : InverseBK a sgn χ) :
    Reverse (a.toAtlas χ sgn) sgn χ := by
  refine ⟨h.sign,h.absent,fun i => (a.level i).d.first,
    fun t m x y hx hy => h.meas t x y hx hy m,?_⟩
  intro t x y hx hy
  rw [h.formula t x y hx hy,integralBK]
  exact congrArg (fun w => w + ∑ m : DivAt N, ∫ u, densityLine N χ sgn t x y m u)
    (tsum_congr (fun i => (a.discrete_eq (χ:=χ) (sgn:=sgn) i t x y).symm))

end Spec

end Estimate
end MX19
