import Order30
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

open scoped Topology
open Metric

def DC (v : ℂ) (n : ℕ) := deriv (fun w => jConst w n) v
def DS (v z : ℂ) := deriv (fun w => PS w z) v

theorem dc_rec (v : ℂ) (n : ℕ) :
    ((n:ℂ)+1)*DC v (n+1) = -DC (v+1) n := by
  have a := ((jc_diff (n+1) v).hasDerivAt.const_mul ((n:ℂ)+1))
  have b := ((jc_diff n (v+1)).hasDerivAt.comp v ((hasDerivAt_id' v).add_const 1)).neg
  simpa only [mul_one] using! a.unique (b.congr_of_eventuallyEq
    (Eventually.of_forall (fun v => jc_rec30 v n)))

theorem dssum {v : ℂ} (hv : -1/2 < v.re) (z : ℂ) :
    HasSum (fun n => DC v n * z^n) (DS v z) := by
  obtain ⟨r,hr,u,hs,h⟩ := ps_control hv z
  have a := Complex.hasSum_deriv_of_summable_norm
    (F:=fun n w => jConst w n*z^n) hs (fun n => ((jc_diff n).mul_const _).differentiableOn)
    isOpen_ball h (mem_ball_self hr)
  have e : ∀ n : ℕ, deriv (fun w => jConst w n*z^n) v = DC v n * z^n :=
    fun n => ((jc_diff n v).hasDerivAt.mul_const (z^n)).deriv
  simp_rw [e] at a
  exact a

end Spec

end Estimate
end MX19
