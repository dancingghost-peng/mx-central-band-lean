import KMell30
import Ladder30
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

theorem dens_scale (c : ℂ) (f : ℝ → ℂ) (s : ℂ) :
    densityM (fun x => c*f x) s = fun x => c*densityM f s x := by
  funext x;unfold densityM;ring

theorem mom_scale (c : ℂ) (f : ℝ → ℂ) (s : ℂ) :
    momentM (fun x => c*f x) s = c*momentM f s := by
  rw [momentM,momentM,dens_scale,integral_const_mul]

theorem real_orders {v s : ℂ} (hv : |v.im| ≤ 7/64) (ha : 7/32 < s.re) :
    0 < ((s+2*Complex.I*v)/2).re ∧ 0 < ((s-2*Complex.I*v)/2).re := by
  rw [abs_le] at hv
  simp;constructor <;> linarith [hv.1,hv.2]

theorem spec_sq (v : ℂ) : (2*Complex.I*v)^2 = mult v := by
  rw [mul_pow,mul_pow,Complex.I_sq,mult];ring

def minus30 (a : ℝ) (ha : 7/32 < a) (v : ℂ) (hv : |v.im| ≤ 7/64) :
    ClassicalKernel a (kernelSign (-1)) (mult v) (waveKernel (-1) v) (maassSymbol (-1) v) := by
  have e : waveKernel (-1) v =
      fun y => 4 * Complex.cosh (π*v) * KK (2*Complex.I*v) y := by
    funext y;rw [waveKernel,if_neg (by norm_num)];rfl
  have k := k_radial (2*Complex.I*v)
  rw [spec_sq] at k
  rw [e,show kernelSign (-1) = -1 by norm_num [kernelSign]]
  refine ⟨scaleR k _,?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := real_orders (s:=(a:ℂ)) hv ha
    rw [dens_scale]
    exact (k_mell h₁ h₂).1.const_mul _
  · intro s hs
    obtain ⟨h₁,h₂⟩ := real_orders (s:=s) hv (by rwa [hs])
    rw [mom_scale,(k_mell h₁ h₂).2,maassSymbol,scalar,if_neg (by norm_num),
      show (s+2*Complex.I*v)/2 = s/2+Complex.I*v by ring,
      show (s-2*Complex.I*v)/2 = s/2-Complex.I*v by ring]
    ring

end Spec

end Estimate
end MX19
