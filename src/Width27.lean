import Build27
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
open Set

def delta (η : ℝ) := min (1/64:ℝ) (η/19200)
def abscissa (d : ℝ) := 7/32+2*d

theorem delta_pos {η : ℝ} (he : 0 < η) : 0 < delta η := by unfold delta; positivity
theorem ab_le {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/64) : |abscissa d| ≤ 1 := by
  unfold abscissa;rw [abs_le];constructor <;> linarith

theorem window_cost {η : ℝ} (he : 0 < η) {H : ℕ} (hh : 1 ≤ (H:ℝ))
    {D R x : ℝ} (hD : 1 ≤ D) (hR : 0 ≤ R) (hu : R ≤ (H:ℝ)^16)
    (hx : Real.exp (-2*x) ≤ D*R) :
    Real.exp (-(abscissa (delta η))*x) ≤ D*(1+R^(7/64:ℝ))*(H:ℝ)^(η/1200) := by
  have hd := delta_pos he
  have hz := min_le_left (1/64:ℝ) (η/19200)
  have hu' := min_le_right (1/64:ℝ) (η/19200)
  let b := 7/64+delta η
  have hb : 0 ≤ b := by unfold b;positivity
  have h₀ : 0 < D := by linarith
  rw [show -abscissa (delta η)*x = -2*x*b by unfold b abscissa;ring,Real.exp_mul]
  apply (Real.rpow_le_rpow (Real.exp_pos _).le hx hb).trans
  rw [Real.mul_rpow h₀.le hR]
  have H0 : 0 < R := pos_of_mul_pos_right ((Real.exp_pos _).trans_le hx) h₀.le
  have a : D^b ≤ D := by
    simpa using Real.rpow_le_rpow_of_exponent_le hD (show b ≤ 1 by unfold b delta; linarith)
  unfold b
  rw [Real.rpow_add H0,mul_assoc D]
  apply mul_le_mul a _ (by positivity) h₀.le
  apply mul_le_mul (le_add_of_nonneg_left zero_le_one) _ (by positivity) (by positivity)
  apply (Real.rpow_le_rpow hR hu hd.le).trans
  rw [← Real.rpow_natCast_mul (by linarith : 0 ≤ (H:ℝ))]
  exact Real.rpow_le_rpow_of_exponent_le hh (by unfold delta;push_cast;linarith)

end Spec

end Estimate
end MX19
