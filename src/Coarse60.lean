import Limit60
import Basis60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

variable {H : ℕ}

theorem envelope (s : Lane) (hh : 64 ≤ (H:ℝ)) (hb : (s.B:ℝ) ≤ H)
    (hx : (s.V:ℝ) ≤ 2*H) (hc : s.C ≤ 4*(H:ℝ)^2) :
    5*s.C/s.Y ≤ (H:ℝ)^5 ∧ 4*s.C^2*s.B ≤ (H:ℝ)^16 := by
  have ha := s.hV
  have hg := s.hb
  have hd := s.hc
  have he := s.Q.pos
  have h := s.posC
  have hp : (1:ℝ) ≤ H := by linarith
  constructor
  · rw [Lane.Y,div_div_eq_mul_div]
    have hm : (1:ℝ) ≤ s.Q.n*(s.c:ℝ) := by exact_mod_cast Nat.mul_pos he hd
    apply (div_le_self (by positivity) hm).trans
    calc
      _ ≤ 5*(4*(H:ℝ)^2)*(2*H*H) := by gcongr
      _ = 40*(H:ℝ)^4 := by ring
      _ ≤ (H:ℝ)^5 := by rw [pow_succ _ 4];nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (H:ℝ)^4 by positivity)]
  · calc
      _ ≤ 4*(4*(H:ℝ)^2)^2*H := by gcongr
      _ = 64*(H:ℝ)^5 := by ring
      _ ≤ (H:ℝ)^2*(H:ℝ)^5 := by gcongr;nlinarith
      _ ≤ (H:ℝ)^16 := by rw [←pow_add];exact pow_le_pow_right₀ hp (by decide)

theorem b_le (s : Scene) (o : s.Basis H) (hh : 1 ≤ (H:ℝ)) (i : s.I) :
    ((s.selected i).B:ℝ) ≤ H :=
  (o.aux i).trans (o.cost.trans (by
    simpa using rpow_le_rpow_of_exponent_le hh (by unfold eps;norm_num : eps/100 ≤ 1)))

end MX60
