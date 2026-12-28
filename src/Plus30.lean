import JDiff30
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

theorem dens_sub30 (f g : ℝ → ℂ) (s : ℂ) :
    densityM (fun y => f y-g y) s = fun y => densityM f s y-densityM g s y := by
  funext x;unfold densityM;ring

theorem pair_j {s v : ℂ} (hv : |v.im| ≤ 7/64) (ha : 7/32 < s.re) (hu : s.re < 1/2) :
    IntegrableOn (densityM (fun y => JJ (2*Complex.I*v) y - JJ (-(2*Complex.I*v)) y) s)
      (Set.Ioi 0) ∧
    momentM (fun y => JJ (2*Complex.I*v) y - JJ (-(2*Complex.I*v)) y) s =
      -maassSymbol 1 v s * (Complex.sinh (π*v)*Complex.I) / π := by
  obtain ⟨hp,hm⟩ := real_orders hv ha
  have hm' : 0 < ((s+ -(2*Complex.I*v))/2).re := hm
  rw [abs_le] at hv
  have h : -1/2 < (2*Complex.I*v).re := by simp;linarith [hv.2]
  have g : -1/2 < (-(2*Complex.I*v)).re := by simp;linarith [hv.1]
  have i := j_absolute h hp hu
  have j := j_absolute g hm' hu
  rw [dens_sub30]
  refine ⟨i.sub j,?_⟩
  rw [momentM,dens_sub30,integral_sub i j,← momentM,← momentM,
    jm_eq h hp hu,jm_eq g hm' hu,jm_diff hp hm,jprod_sym,
    show (π:ℂ)*(2*Complex.I*v)/2 = π*v*Complex.I by ring,Complex.sin_mul_I]

def plus_nz30 (a : ℝ) (ha : 7/32 < a) (hu : a < 1/2)
    (v : ℂ) (hv : |v.im| ≤ 7/64) (hn : v ≠ 0) :
    ClassicalKernel a (kernelSign 1) (mult v) (waveKernel 1 v) (maassSymbol 1 v) := by
  have e : waveKernel 1 v = fun y =>
      π*Complex.I / Complex.sinh (π*v) * (JJ (2*Complex.I*v) y - JJ (-(2*Complex.I*v)) y) := by
    funext y;rw [waveKernel,if_pos rfl,evenJ,if_neg hn,neg_mul,neg_mul];rfl
  have k := j_radial (v:=2*Complex.I*v) (by rw [abs_le] at hv;simp;linarith [hv.2])
  have k' := j_radial (v:=-(2*Complex.I*v)) (by rw [abs_le] at hv;simp;linarith [hv.1])
  rw [spec_sq] at k
  rw [neg_sq,spec_sq] at k'
  rw [e,show kernelSign 1 = 1 by norm_num [kernelSign]]
  refine ⟨scaleR (subR k k') _,?_,?_⟩
  · rw [dens_scale]
    exact (pair_j (s:=(a:ℂ)) hv ha hu).1.const_mul _
  · intro s hs
    rw [mom_scale,(pair_j (s:=s) hv (by rwa [hs]) (by rwa [hs])).2]
    have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hm := nsinh30 hv hn
    field_simp
    ring_nf
    simp [Complex.I_sq]

end Spec

end Estimate
end MX19
