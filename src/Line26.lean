import Atlas26
import EisInt26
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

theorem top_nn {m : ℕ} (p : Schedule m) (t : ℝ) : 0 ≤ p.top t :=
  mul_nonneg p.hb (by positivity)
set_option maxRecDepth 12000 in
theorem integrable_cont (waves : Waves a U L E) (b : Budget H U L) (he : 0 ≤ E)
    (hk : 0 ≤ K) (m : DivAt N) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hm : AEStronglyMeasurable (fun u => a.cont t m u x y) volume) :
    Integrable (fun u => a.cont t m u x y) := by
  let C := (b.plan E he).top t * priceEntry N m x K * priceEntry N m y K
  have hc : 0 ≤ C := by
    have := top_nn (b.plan E he) t
    unfold C priceEntry
    exact mul_nonneg (mul_nonneg this (by positivity)) (by positivity)
  apply ((int_price m).const_mul C).mono' hm
  filter_upwards with u
  have h := (b.osc he (waves.right t u)).decay
  have h₁ := estimate_eis hx m hk (a.zeta u)
  have h₂ := estimate_eis hy m hk (a.zeta u)
  change ‖a.h t u * eisen N m u (recip u) x * star (eisen N m u (recip u) y)‖ ≤ _
  rw [norm_mul,norm_mul,norm_star]
  apply le_trans _ (high (boxJ u) hc)
  apply (mul_le_mul (mul_le_mul h h₁ (by positivity) ((norm_nonneg _).trans h)) h₂
    (by positivity) (mul_nonneg ((norm_nonneg _).trans h) ((norm_nonneg _).trans h₁))).trans
  change _ / ((2:ℝ)^boxJ u)^204 * _ * _ ≤ _
  exact le_of_eq (by unfold C;ring)

end Spec

end Estimate
end MX19
