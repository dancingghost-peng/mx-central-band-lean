import Shape24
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

def target (D : Finset ℕ) (X P r : ℕ) (Y Z : ℝ) :=
  (1+Real.sqrt (Real.sqrt X / P)) * Real.sqrt (D.card * Y) *
     (1+Real.sqrt (D.card*(Y+r*Z)/P))

theorem compare8 (D : Finset ℕ) (X P r : ℕ) {Y Z : ℝ} (hy : 0 < Y) (hz : 0 < Z) :
    eight D X P r Y Z ≤ 2*target D X P r Y Z := by
  let m := Real.sqrt X / P
  let a := (D.card:ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hm : 0 ≤ m := by unfold m; positivity
  have hmove : 0 ≤ move X P := zero_le_one.trans (move_ge _ _)
  have h₀ : move X P ≤ (1+Real.sqrt m)^2 := by
    change 1+m ≤ _
    nlinarith [Real.sq_sqrt hm,Real.sqrt_nonneg m]
  let v := 2 * ((1+Real.sqrt m)*Real.sqrt (a*Y))
  let u := Real.sqrt (a*(Y+r*Z)/P)
  have hv : 0 ≤ v := by unfold v; positivity
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have h₁ : Real.sqrt (move X P*(a*(2*Y))) ≤ v := by
    rw [Real.sqrt_le_left hv]
    apply (mul_le_mul_of_nonneg_right h₀ (show 0 ≤ a*(2*Y) by positivity)).trans
    unfold v
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [show 0 ≤ (1+Real.sqrt m)^2*(a*Y) by positivity]
  have h₂ : Real.sqrt (move X P*((Y^2+4*r*Z*Y)/P))*a ≤ v*u := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have ht : Y^2+4*r*Z*Y ≤ 4*Y*(Y+r*Z) := by nlinarith
    apply le_trans (b:=(1+Real.sqrt m)^2*(4*Y*(Y+r*Z)/P)*a^2)
    · gcongr
    unfold v u
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  apply (add_le_add h₁ h₂).trans
  change v+v*u ≤ 2*(((1+Real.sqrt m)*Real.sqrt (a*Y))*(1+u))
  unfold v
  exact le_of_eq (by ring)

end Estimate
end MX19
