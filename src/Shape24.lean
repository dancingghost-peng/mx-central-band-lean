import Scalar24
import Sizes24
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

def base (D : Finset ℕ) (Y : ℝ) := Real.sqrt (D.card*(2*Y))
def eight (D : Finset ℕ) (X P r : ℕ) (Y Z : ℝ) :=
  Real.sqrt (move X P*(D.card*(2*Y))) +
  Real.sqrt (move X P*((Y^2+4*r*Z*Y)/P))*D.card

theorem base_le (D : Finset ℕ) (X P r : ℕ) {Y Z : ℝ} (hy : 0 ≤ Y) :
    base D Y ≤ eight D X P r Y Z := by
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_left (by positivity) (move_ge X P))
theorem eight_nn (D : Finset ℕ) (X P r : ℕ) (Y Z : ℝ) : 0 ≤ eight D X P r Y Z := by
  unfold eight; positivity

theorem sqrt_diag {a p g u w m A A' L Y κ : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hg : 0 ≤ g) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hm : 0 ≤ m) (hA : 0 ≤ A') (hL : 0 ≤ L) (hk : 0 ≤ κ)
    (h₀ : p ≤ κ*m) (h₁ : g*u*w ≤ κ) (h₂ : A' ≤ A) (h₃ : a*L ≤ 2*Y) :
    Real.sqrt a * (Real.sqrt (p*g) * Real.sqrt (A'*u*(L*w))) ≤
      κ * Real.sqrt (m*(A*(2*Y))) := by
  rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul ha,← Real.sqrt_sq hk,
    ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc
    _ = p*(g*u*w)*(A'*(a*L)) := by ring
    _ ≤ (κ*m)*κ*(A*(2*Y)) := by have := hA.trans h₂; gcongr
    _ = _ := by ring

theorem sqrt_geom {a p g u m A A' R R' κ : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hg : 0 ≤ g) (hu : 0 ≤ u)
    (hm : 0 ≤ m) (hA : 0 ≤ A') (hR : 0 ≤ R') (hk : 0 ≤ κ)
    (h₀ : p ≤ κ*m) (h₁ : g*u^2 ≤ κ) (h₂ : A' ≤ A) (h₃ : a*R' ≤ R) :
    Real.sqrt a * (Real.sqrt (p*g*R') * (A'*u)) ≤
      κ * (Real.sqrt (m*R)*A) := by
  rw [mul_comm A',← mul_assoc _ u,← mul_assoc,← mul_assoc κ]
  apply mul_le_mul _ h₂ hA (by have := (mul_nonneg ha hR).trans h₃; positivity)
  rw [← Real.sqrt_sq hu,← Real.sqrt_mul (by positivity),← Real.sqrt_mul ha,
    ← Real.sqrt_sq hk,← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc
    _ = p*(g*u^2)*(a*R') := by ring
    _ ≤ (κ*m)*κ*R := by gcongr
    _ = _ := by ring

end Estimate
end MX19
