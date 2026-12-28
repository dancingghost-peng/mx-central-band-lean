import Euler91
import Diff37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {s t : ℝ}

theorem derivative (e : 0<s) :
    HasDerivAt k ((-sigma/2)*rho (sigma+1) s / (4*π)) s := by
  apply ((rho_diff sigma sig e).div_const (4*π)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds e] with y h
  exact k_rho h

theorem flux (e : 0<s) :
    F s = sigma*s*(s+2)/(8*π) * rho (sigma+1) s := by
  rw [F,D,(derivative e).deriv]
  ring

def transport (s t : ℝ) := sigma*((t*(1-t))^sigma*(s/2+t)^(-(sigma+1)))
def defect (s t : ℝ) := sigma*(sigma+1)*s*(s+2)/4 * R (sigma+1+1) s t -
  sigma*(s+1) * R (sigma+1) s t - R sigma s t

theorem transport_der (e : 0<s) (h : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (transport s) (defect s t) t := by
  have a := h.1
  have b := sub_pos.mpr h.2
  have u := ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)).rpow_const
    (p:=sigma) (Or.inr sigma_spec.1.le)
  have v := ((hasDerivAt_id' t).const_add (s/2)).rpow_const
    (p:=-(sigma+1)) (Or.inl (show s/2+t ≠ 0 by positivity))
  convert! (u.mul v).const_mul sigma using 1
  rw [defect,show R sigma s t = sigma*(sigma-1)*R sigma s t by rw [sigma_spec.2,one_mul]]
  simp only [Pi.mul_apply,R,show -(sigma+1+1)= -(sigma+1)-1 by ring,
    show -(sigma+1)= -sigma-1 by ring,Real.rpow_sub_one (by positivity : s/2+t≠0),
    Real.rpow_sub_one (by positivity : t*(1-t)≠0)]
  field_simp
  ring

theorem ode_int (e : 0<s) :
    sigma*(sigma+1)*s*(s+2)/4 * rho (sigma+1+1) s -
      sigma*(s+1)*rho (sigma+1) s - rho sigma s = 0 := by
  have c : ContinuousOn (transport s) (Icc 0 1) := by
    intro t ht
    have := ht.1
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.mul (((continuousAt_id.mul
      (continuousAt_const.sub continuousAt_id)).rpow_const (Or.inr sig.le)).mul
        (((show ContinuousAt (fun _ : ℝ => s/2) t from continuousAt_const).add
          continuousAt_id).rpow_const (Or.inl (show s/2+t≠0 by positivity))))
  have i := (R_int (sigma+1+1) e).const_mul (sigma*(sigma+1)*s*(s+2)/4)
  have j := (R_int (sigma+1) e).const_mul (sigma*(s+1))
  have q : IntegrableOn (defect s) (Ioc 0 1) := (i.sub j).sub (R_int _ e)
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one c
    (fun _ h => transport_der e h) ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr q)
  rw [intervalIntegral.integral_of_le zero_le_one] at v
  unfold defect at v
  have y : Integrable (fun t => sigma*(sigma+1)*s*(s+2)/4 * R (sigma+1+1) s t -
      sigma*(s+1) * R (sigma+1) s t) (volume.restrict (Ioc 0 1)) := i.sub j
  rw [integral_sub y (R_int sigma e),integral_sub i j,integral_const_mul,integral_const_mul] at v
  simpa only [rho,transport,sub_self,zero_mul,one_mul,Real.zero_rpow sig.ne',mul_zero] using v

theorem ode (e : 0<s) : HasDerivAt F (-k s) s := by
  have j := (quad37 s).const_mul (sigma/(8*π))
  have u := j.mul (rho_diff (sigma+1) (by have := sig;positivity) e)
  have q : F =ᶠ[𝓝 s] (fun y => sigma/(8*π)*(y*(y+2))) * rho (sigma+1) := by
    filter_upwards [Ioi_mem_nhds e] with y hy
    rw [flux hy,Pi.mul_apply]
    ring
  convert! u.congr_of_eventuallyEq q using 1
  rw [k_rho e]
  linear_combination (1/(4*π)) * ode_int e
end MX91
