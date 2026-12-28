import Moment37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


variable {s l : ℝ} {f : ℍ → ℝ} {z : ℍ}
def momEq37 (f : ℍ → ℝ) (z : ℍ) (l : ℝ) :=
  ∀ s : ℝ, 0 < s → 6*(s*(s+2))*M37 1 f z s -
    18*(s+1)*M37 2 f z s + (12+l)*M37 3 f z s = 0

theorem zeroDer37 {g : ℝ → ℝ} {d : ℝ} (e : 0 < s) (t : HasDerivAt g d s)
    (v : ∀ r, 0 < r → g r = 0) : d = 0 :=
  t.unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds e] with r hr;exact v _ hr))

theorem mOne37 (c : Continuous f) (z : ℍ) (e : 0 < s) :
    HasDerivAt (M37 1 f z) (B37 f z s) s := by
  simpa only [Nat.cast_zero,zero_add,one_mul,M37zero] using M37der c z e 0
theorem mTwo37 (c : Continuous f) (z : ℍ) (e : 0 < s) :
    HasDerivAt (M37 2 f z) (2*M37 1 f z s) s := by
  convert! M37der c z e 1 using 1;norm_num
theorem mThree37 (c : Continuous f) (z : ℍ) (e : 0 < s) :
    HasDerivAt (M37 3 f z) (3*M37 2 f z s) s := by
  convert! M37der c z e 2 using 1;norm_num

theorem quad37 (s : ℝ) : HasDerivAt (fun r => r*(r+2)) (2*(s+1)) s := by
  convert! (hasDerivAt_id' s).mul ((hasDerivAt_id' s).add_const 2) using 1;ring

theorem eqTwo37 (c : Continuous f) (h : momEq37 f z l) (e : 0 < s) :
    2*(s*(s+2))*B37 f z s - 8*(s+1)*M37 1 f z s + (6+l)*M37 2 f z s = 0 := by
  have t := ((((quad37 s).const_mul 6).mul (mOne37 c z e)).sub
    ((((hasDerivAt_id' s).add_const 1).const_mul 18).mul (mTwo37 c z e))).add
      ((mThree37 c z e).const_mul (12+l))
  have b := zeroDer37 e t h
  linear_combination (1/3)*b

theorem bDiff37 (c : Continuous f) (h : momEq37 f z l) (e : 0 < s) :
    DifferentiableAt ℝ (B37 f z) s := by
  have t := (((((hasDerivAt_id' s).add_const 1).const_mul 8).mul (mOne37 c z e)).sub
    ((mTwo37 c z e).const_mul (6+l))).div ((quad37 s).const_mul 2) (by positivity)
  apply t.differentiableAt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds e] with r hr
  change 0 < r at hr
  refine (eq_div_iff (by positivity)).mpr ?_
  dsimp only [Pi.mul_apply,Pi.sub_apply]
  linear_combination eqTwo37 c h hr

theorem eqOne37 (c : Continuous f) (h : momEq37 f z l) (e : 0 < s) :
    s*(s+2)*deriv (B37 f z) s - 2*(s+1)*B37 f z s + (2+l)*M37 1 f z s = 0 := by
  have t := ((((quad37 s).const_mul 2).mul (bDiff37 c h e).hasDerivAt).sub
    ((((hasDerivAt_id' s).add_const 1).const_mul 8).mul (mOne37 c z e))).add
      ((mTwo37 c z e).const_mul (6+l))
  have b := zeroDer37 e t (fun _ d => eqTwo37 c h d)
  linear_combination (1/2)*b

theorem ballODE37 (c : Continuous f) (h : momEq37 f z l) (e : 0 < s) :
    HasDerivAt (deriv (B37 f z)) (-l*(B37 f z s/s)/(s+2)) s := by
  have t := (((((hasDerivAt_id' s).add_const 1).const_mul 2).mul
    (bDiff37 c h e).hasDerivAt).sub ((mOne37 c z e).const_mul (2+l))).div (quad37 s)
      (by positivity)
  have r := eqOne37 c h e
  have eq : deriv (B37 f z) =ᶠ[𝓝 s] (fun v =>
      (2*(v+1)*B37 f z v-(2+l)*M37 1 f z v)/(v*(v+2))) := by
    filter_upwards [Ioi_mem_nhds e] with v hv
    change 0 < v at hv
    rw [eq_div_iff (by positivity)]
    linear_combination eqOne37 c h hv
  convert! t.congr_of_eventuallyEq eq using 1
  simp only [Pi.mul_apply,Pi.sub_apply]
  field_simp
  linear_combination -2*(s+1)*r

end Spec
end Estimate
end MX19
