import ZeroInt30
import Analytic28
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

theorem jprod_zero {s : ℂ} (ha : 7/32 < s.re) :
    DifferentiableAt ℂ (jprod s) 0 := by
  have h₁ : DifferentiableAt ℂ (fun z => (s+z)/2) 0 := by fun_prop
  have h₂ : DifferentiableAt ℂ (fun z => (s-z)/2) 0 := by fun_prop
  have e₁ := (gamma_diff (z:=(s+0)/2) (by simp;linarith)).comp 0 h₁
  have e₂ := (gamma_diff (z:=(s-0)/2) (by simp;linarith)).comp 0 h₂
  exact (((e₁.const_mul (powerPi s)).mul e₂).mul_const _)

theorem diff_near30 {s : ℂ} (ha : 7/32 < s.re) (hu : s.re < 1/2) :
    (fun v => momentM (JJ v) s - momentM (JJ (-v)) s) =ᶠ[𝓝 (0:ℂ)]
    (fun v => -jprod s v * Complex.sin (π*v/2) / π) := by
  filter_upwards [closedBall_mem_nhds (0:ℂ) (show 0 < (2*(1/16):ℝ) by norm_num)] with v hv
  obtain ⟨hl,hr⟩ := abs_le.mp (near_zero30 hv)
  have hp : 0 < ((s+v)/2).re := by simp;linarith
  have hm : 0 < ((s-v)/2).re := by simp;linarith
  rw [jm_eq (by linarith) hp hu,jm_eq (v:=-v) (by simp;linarith) hm hu,jm_diff hp hm]

theorem zero_moment30 {s : ℂ} (ha : 7/32 < s.re) (hu : s.re < 1/2) :
    -4 * momentM (dj 0) s = maassSymbol 1 0 s := by
  have d := (dj_mell ha hu).2
  have dn : HasDerivAt (fun w => momentM (JJ w) s) (momentM (dj 0) s) (-(0:ℂ)) := by simpa using d
  have d' := d.sub (dn.comp (0:ℂ) (hasDerivAt_id' (0:ℂ)).neg)
  have g := ((hasDerivAt_id' (0:ℂ)).const_mul (π:ℂ)).div_const 2
  have e := (((jprod_zero ha).hasDerivAt.neg.mul g.csin).div_const (π:ℂ))
  have eq := d'.unique (e.congr_of_eventuallyEq (diff_near30 ha hu))
  have hs := jprod_sym s 0
  simp only [mul_zero,zero_div,Complex.cos_zero,Complex.sin_zero,mul_one,zero_add] at eq hs
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [← hs]
  field_simp at eq
  rw [Pi.neg_apply] at eq
  linear_combination -eq

end Spec

end Estimate
end MX19
