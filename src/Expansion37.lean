import Energy37
import Taylor37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


namespace Sol37
variable {l a : ℝ} {y : ℝ → ℝ}

theorem expansion (u : Sol37 l a y) :
    ratio37 (fun s => y s - a*s) 2 (-l*a/4) := by
  have i : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have t : ratio37 (fun s => -l*(y s/s)/(s+2)) 0 (-l*a/2) := by
    unfold ratio37
    simpa using! (u.mass.const_mul (-l)).div (i.add_const 2) (by norm_num)
  have v : Tendsto (fun s => deriv y s - a) (𝓝[>] 0) (𝓝 0) := by
    simpa using u.slope.sub_const a
  have b := rise37 (fun r hr => (u.eqn r hr).sub_const a) v t
  have e : Tendsto (fun s => y s - a*s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tends37 u.mass).sub (i.const_mul a)
  have h (r : ℝ) (hr : 0 < r) : HasDerivAt (fun s => y s - a*s) (deriv y r-a) r := by
    simpa using! (u.diff r hr).hasDerivAt.sub ((hasDerivAt_id' r).const_mul a)
  convert! rise37 h e b using 1
  norm_num;ring

theorem fourth (u : Sol37 l a y) :
    ratio37 (fun t => y (cosh t - 1) - a*t^2/2) 4 (a/24-l*a/16) := by
  have t₀ := u.expansion
  have t₁ := coshTwo37
  have t₂ := coshFour37
  unfold ratio37 at t₀ t₁ t₂
  have t := t₀.comp coshGT37
  have i := (t.mul (t₁.pow 2)).add
    (t₂.const_mul a)
  have e : (-l*a/4)*(1/2)^2 + a*(1/24) = a/24-l*a/16 := by ring
  rw [e] at i
  apply i.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have v : 0 < cosh x - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr (ne_of_gt hx))
  have w : 0 < x := hx
  simp only [Function.comp_apply]
  field_simp
  ring
end Sol37

end Spec
end Estimate
end MX19
