import Half27
import Arc27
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

theorem poisson_general (y : ℝ) (t : ℂ) (ht : 0 ≤ t.re) :
    besselJ (t) (4*π*y) =
      prefZ y t / π * ∫ x in Set.Ioo (0:ℝ) π,
        (Real.cos (4*π*y*Real.cos x):ℂ)*angZ t x := by
  rw [besselJ,cosine_sum _ ht,← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [angular_beta _ ht,beta_term _ ht]


theorem poisson_formula (y t : ℝ) :
    besselJ (orderP t) (4*π*y) =
      pref y t / π * ∫ x in Set.Ioo (0:ℝ) π,
        (Real.cos (4*π*y*Real.cos x):ℂ)*angleP t x :=
  poisson_general y (orderP t) (by simp [orderP])

def actualPoisson : PoissonJ :=
  poissonOfIntegral (fun y t _ => poisson_formula y t)

theorem j_bound : Jinput 2 := actualPoisson.bound

end Spec

end Estimate
end MX19
