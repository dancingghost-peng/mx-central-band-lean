import JLap30
import Minus30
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
def jm (v s : ℂ) := powerPi s * Complex.Gamma ((s+v)/2) / Complex.Gamma (1-(s-v)/2) / 2
theorem j_dy30 (s v : ℂ) (y : ℝ) (hy : 0 < y) :
    (dyY y:ℂ) * (jScaled v (sqY y) * pl (sqY y) (-(1-(s-v)/2))) =
    (2 * pl (2*π) s) * densityM (JJ v) s y := by
  have hp : 0 < 2*π*y := by positivity
  have e : pl (2*π*y) (s-2) = (pl (2*π) s * pl y s) / (↑(2*π*y:ℝ):ℂ)^2 := by
    rw [sub_eq_add_neg,← pl_mul,pl_neg,show (2:ℂ) = ↑(2:ℕ) by norm_num,pl_nat hp,
      div_eq_mul_inv]
    have z : pl (2*π*y) s = pl (2*π) s * pl y s := by
      rw [pl,pl,pl,← Complex.exp_add,Real.log_mul (by positivity) hy.ne',
        Complex.ofReal_add,mul_add]
    rw [z]
  rw [jScaled_eq hy,pl_sqY,mul_assoc (besselJ _ _),pl_mul,
    show v+2*(-(1-(s-v)/2)) = s-2 by ring,e,densityM,JJ]
  change _ = (2*pl (2*π) s)*(_ * pl y s / (y:ℂ))
  have hn : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpi : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold dyY
  push_cast;field_simp

theorem j_moment {s v : ℂ} (hν : -1/2 ≤ v.re) (ha : 0 < ((s+v)/2).re)
    (hu : s.re < 1/2) (hi : IntegrableOn (densityM (JJ v) s) (Set.Ioi 0)) :
    momentM (JJ v) s = jm v s := by
  have hb : 0 < (1-(s-v)/2).re := by simp;linarith
  have hab : (s+v)/2+(1-(s-v)/2) = 1+v := by ring
  obtain ⟨h,e⟩ := sq_change (f:=fun x => jScaled v x * pl x (-(1-(s-v)/2)))
    (hi.const_mul (2*pl (2*π) s)) (j_dy30 s v)
  have l := lap_j30 hν 1
  simp only [one_mul] at l
  have he := lap_dual (jScaled_meas v) ha hb hab h (α:=1) (by simpa only [one_mul] using l)
  rw [he,one_mul,integral_const_mul] at e
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α:=ℂ)) (pl_ne (2*π) s))
  rw [momentM,← e,jm,powerPi,← pl_pow (by positivity : 0 < 2*π),pl_neg]
  have hn := pl_ne (2*π) s
  field_simp

end Spec

end Estimate
end MX19
