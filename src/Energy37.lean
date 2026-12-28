import Solution37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


namespace Sol37
variable {l a b : ℝ} {y w : ℝ → ℝ}

theorem combine (u : Sol37 l a y) (v : Sol37 l b w) :
    Sol37 l 0 (fun s => b * y s - a * w s) := by
  let f := fun s => b * y s - a * w s
  have t (s : ℝ) (e : 0 < s) : HasDerivAt f (b * deriv y s - a * deriv w s) s :=
    ((u.diff s e).hasDerivAt.const_mul b).sub ((v.diff s e).hasDerivAt.const_mul a)
  have r : b*a - a*b = 0 := by ring
  refine ⟨fun s e => (t s e).differentiableAt,?_,?_,?_⟩
  · intro s e
    have d := ((u.eqn s e).const_mul b).sub ((v.eqn s e).const_mul a)
    have q : deriv f =ᶠ[𝓝 s] (fun x => b*deriv y x - a*deriv w x) := by
      filter_upwards [Ioi_mem_nhds e] with x hx
      exact (t x hx).deriv
    convert! d.congr_of_eventuallyEq q using 1
    ring
  · have p := (u.mass.const_mul b).sub (v.mass.const_mul a)
    rw [r] at p
    apply p.congr'
    filter_upwards with s
    ring
  have p := (u.slope.const_mul b).sub (v.slope.const_mul a)
  rw [r] at p
  apply p.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (t s hs).deriv.symm

def energy (l : ℝ) (y : ℝ → ℝ) (s : ℝ) :=
  (deriv y s)^2 + l * (y s)^2 / (s*(s+2))

theorem de (u : Sol37 l a y) (s : ℝ) (e : 0 < s) :
    HasDerivAt (energy l y) (-(2*(s+1))*l*(y s)^2 / (s*(s+2))^2) s := by
  have t := ((u.eqn s e).pow 2).add ((((u.diff s e).hasDerivAt.pow 2).const_mul l).div
    (quad37 s) (by positivity))
  convert! t using 1
  norm_num [Pi.pow_apply]
  field_simp
  ring

theorem zeroSolution (hl : 0 < l) (u : Sol37 l 0 y) (s : ℝ) (e : 0 < s) : y s = 0 := by
  have j : DifferentiableOn ℝ (energy l y) (Ioi 0) :=
    fun x hx => (u.de x hx).differentiableAt.differentiableWithinAt
  have r : AntitoneOn (energy l y) (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) j.continuousOn
      (j.mono interior_subset)
    intro x hx
    have h : 0 < x := interior_subset hx
    rw [(u.de x h).deriv,neg_mul,neg_mul,neg_div]
    exact neg_nonpos.mpr (by positivity)
  have lim : Tendsto (energy l y) (𝓝[>] 0) (𝓝 0) := by
    have i : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have b := (u.slope.pow 2).add (((u.mass.mul (tends37 u.mass)).const_mul l).div
      (i.add_const 2) (by norm_num))
    norm_num at b
    apply b.congr'
    filter_upwards with x
    simp only [energy,div_eq_mul_inv,mul_inv_rev]
    ring
  have b : energy l y s ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT e] with x hx hx'
    exact r hx e hx'.2.le
  by_contra z
  exact (not_lt.mpr b) (by unfold energy;positivity)

theorem compare (hl : 0 < l) (u : Sol37 l a y) (v : Sol37 l b w)
    (s : ℝ) (e : 0 < s) : b * y s = a * w s :=
  sub_eq_zero.mp ((u.combine v).zeroSolution hl s e)
end Sol37

end Spec
end Estimate
end MX19
