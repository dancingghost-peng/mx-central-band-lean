import Mother25
import Asymptotic25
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


namespace Mother
variable {m : Mother} {a : Source23} {r : ℤ} {v d : ℕ} {L y : ℝ}

structure Position (m : Mother) (a : Source23) (r : ℤ) (v d : ℕ) (L y : ℝ) where
  i : Axes
  bound : ‖i‖ ≤ m.size
  c : Plane
  bump : ∀ x, a.bump x = m.bump (x+c)
  freq : L * i 9 * Real.exp (c 1-c 0) = y
  twist : L * i 10 * Real.exp (c 1) = ((r:ℝ)*v)⁻¹
  original : ∀ x : Plane,
    (a.p d (x 0)).f y = m.amplitude (i,x+c) *
      m.g (L*m.u (i,x+c)) * m.h (L*m.v (i,x+c)) * char25 (L*m.first (i,x+c))

namespace Position
variable (p : Position m a r v d L y)

theorem osc (x : Plane) :
    Source23.oscill r v y x = char25 (L*second (p.i,x+p.c)) := by
  unfold Source23.oscill char25
  rw [← Circle.coe_mul,← AddChar.map_add_eq_mul]
  congr 2
  simp only [second,PiLp.add_apply]
  rw [show x 1+p.c 1-(x 0+p.c 0) = (p.c 1-p.c 0)+(x 1-x 0) by ring,
    Real.exp_add, Real.exp_sub (x 1), Real.exp_add (x 1), div_eq_mul_inv (-Real.exp (x 1))]
  linear_combination (Real.exp (x 1)/Real.exp (x 0))*p.freq + Real.exp (x 1)*p.twist

theorem sample (p : Position m a r v d L y) :
    m.profile.Sample L (a.sheets r v y d) := by
  refine ⟨p.i,?_,p.c,?_,?_⟩
  · exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact p.bound)
  · change tsupport (a.fibre r v y d) ⊆ (fun x => x+p.c) ⁻¹' tsupport (⇑m.bump)
    apply closure_minimal _ (isClosed_tsupport _ |>.preimage (continuous_id.add continuous_const))
    intro x hx
    apply subset_closure
    change m.bump (x+p.c) ≠ 0
    intro hz
    exact hx (by rw [Source23.fibre,p.bump,hz,zero_mul])
  · intro x
    change a.fibre r v y d x = m.bump (x+p.c) * m.amplitude (p.i,x+p.c) *
      m.g (L*m.u (p.i,x+p.c)) * m.h (L*m.v (p.i,x+p.c)) *
      char25 (L*(m.first (p.i,x+p.c)+second (p.i,x+p.c)))
    rw [Source23.fibre,p.original,p.bump,p.osc,mul_add]
    simp only [char25,AddChar.map_add_eq_mul,Circle.coe_mul]
    ring
end Position
end Mother

end Estimate
end MX19
