import Length25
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


def allowance (ε : ℝ) := ε/19200
def charge (ε K : ℝ) (H m : ℕ) := K*Real.log H*(m:ℝ)^(allowance ε)
theorem rates {ε : ℝ} (he : 0 < ε) (K : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ m ≤ H^16, charge ε K H m ≤ slack ε H := by
  filter_upwards [slow_log (show 0 < ε/2 by positivity) K 1,eventually_ge_atTop 2] with H hc hH
  rw [pow_one] at hc
  intro m hm
  have ht : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hm' : (m:ℝ) ≤ (H:ℝ)^16 := by exact_mod_cast hm
  apply (mul_le_mul hc (Real.rpow_le_rpow (by positivity) hm'
    (show 0 ≤ allowance ε by unfold allowance; positivity)) (by positivity)
    (by unfold slack; positivity)).trans
  rw [← Real.rpow_natCast_mul ht.le,slack,slack,← Real.rpow_add ht]
  exact le_of_eq (congrArg (fun r : ℝ => (H:ℝ)^r) (by unfold allowance; push_cast; ring))

structure Ready (H : ℕ) (ε K A W : ℝ) (p : Test) : Prop where
  up : 1 ≤ H
  rate : ∀ m ≤ H^16, charge ε K H m ≤ slack ε H
  length : (bits16 H:ℝ)+1 ≤ slack ε H
  base : kernelBase A ≤ slack ε H
  weil : W ≤ slack ε H
  band : bandC p ≤ slack ε H

theorem prepare {ε : ℝ} (he : 0 < ε) (K A W : ℝ) (p : Test) :
    ∀ᶠ H : ℕ in atTop, Ready H ε K A W p := by
  filter_upwards [rates he K,bits16_cost he,
    ready he (le_refl 0) (max (kernelBase A) (max W (bandC p))),eventually_ge_atTop 1]
    with H h h' a b
  have hc := a.2.1
  simp only [max_le_iff] at hc
  exact ⟨b,h,h',hc.1,hc.2.1,hc.2.2⟩

end Estimate
end MX19
