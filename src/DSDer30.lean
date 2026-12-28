import DS30
import ZeroInt30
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
theorem ds_der {v : ℂ} (h : -1/2 < v.re) (z : ℂ) :
    HasDerivAt (DS v) (-DS (v+1) z) z := by
  let R := ‖z‖ + 1
  have hu : -1/2 < (v+1).re := by simp;linarith
  have hr : 0 ≤ R := by unfold R;positivity
  have hz : z ∈ ball (0:ℂ) R := by simp [R]
  have he : DS v = fun x => DC v 0 + ∑' n : ℕ, DC v (n+1) * x^(n+1) := by
    funext x;rw [← (dssum h x).tsum_eq,(dssum h x).summable.tsum_eq_zero_add,pow_zero,mul_one]
  rw [he]
  have d := hasDerivAt_tsum_of_isPreconnected
    (g:=fun n : ℕ => fun x : ℂ => DC v (n+1)*x^(n+1))
    (g':=fun n : ℕ => fun x : ℂ => -(DC (v+1) n*x^n))
    (dssum hu (R:ℂ)).summable.norm
    isOpen_ball (convex_ball _ _).isPreconnected
    (by
      intro n x _
      convert! (((hasDerivAt_id' x).pow (n+1)).const_mul (DC v (n+1))) using 1
      rw [Nat.add_sub_cancel_right,Nat.cast_add,Nat.cast_one]
      linear_combination -x^n * dc_rec v n)
    (by
      intro n x hx
      have l : ‖x‖ < R := by simpa using hx
      simp only [norm_neg,norm_mul,norm_pow,Complex.norm_of_nonneg hr]
      gcongr)
    hz ((summable_nat_add_iff 1).mpr (dssum h z).summable) hz
  rw [tsum_neg,(dssum hu z).tsum_eq] at d
  exact d.const_add _

theorem dj_form {v : ℂ} (h : -1/2 < v.re) {y : ℝ} (hy : 0 < y) :
    dj v y = pl (ray y) v * ((↑(Real.log (ray y)):ℂ)*PS v (sqY y)+DS v (sqY y)) := by
  unfold dj
  simp_rw [j_form _ hy]
  unfold pl
  rw [(((hasDerivAt_id' v).mul_const (↑(Real.log (ray y)):ℂ)).cexp.fun_mul
    (ps_order h (sqY y)).hasDerivAt).deriv]
  unfold DS;ring

theorem logray {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => (↑(Real.log (ray x)):ℂ)) (1/(y:ℂ)) y := by
  have d : HasDerivAt ray (2*π) y := by
    simpa only [mul_one] using! (hasDerivAt_id' y).const_mul (2*π)
  convert! (d.log (ray_pos hy).ne').ofReal_comp using 1
  unfold ray;push_cast
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

theorem dj_first {v : ℂ} (h : -1/2 < v.re) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (dj v) ((JJ v y + v*dj v y - wave30 y*dj (v+1) y)/y) y := by
  have e := (ps_der h.le (sqY y)).comp_ofReal.scomp y (dsqY y)
  have g := (ds_der h (sqY y)).comp_ofReal.scomp y (dsqY y)
  have hx : dj v =ᶠ[𝓝 y] (fun x => pl (ray x) v *
      ((↑(Real.log (ray x)):ℂ)*PS v (sqY x)+DS v (sqY x))) := by
    filter_upwards [Ioi_mem_nhds hy] with x hu;exact dj_form h hu
  apply HasDerivAt.congr_of_eventuallyEq _ hx
  convert! (dpl hy v).mul (((logray hy).mul e).add g) using 1
  rw [j_form v hy,dj_form h hy,dj_form (v:=v+1) (by simp;linarith) hy,pmul (ray_pos hy),
    wav_eq,Complex.real_smul,Complex.real_smul]
  simp only [Function.comp_def,Pi.mul_apply,Pi.add_apply]
  have hn := Complex.ofReal_ne_zero.mpr hy.ne'
  unfold ray
  push_cast;field_simp;ring

theorem three_j30 {v : ℂ} (h : -1/2 < v.re) {y : ℝ} (hy : 0 < y) :
    2*(v+1)*JJ (v+1) y = wave30 y*(JJ v y + JJ (v+1+1) y) := by
  have e := (j_first (up30 h.le) y hy).unique (j_up h.le y hy)
  rw [div_left_inj' (Complex.ofReal_ne_zero.mpr hy.ne'),step30] at e
  linear_combination e

theorem three_dj30 {y : ℝ} (hy : 0 < y) :
    2*JJ 1 y + 2*dj 1 y = wave30 y*(dj 0 y + dj (1+1) y) := by
  have d₀ := (j_order (v:=0) (by norm_num) hy).hasDerivAt
  have d₁ := (j_order (v:=0+1) (by norm_num) hy).hasDerivAt.comp (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).add_const 1)
  have d₂ := (j_order (v:=0+1+1) (by norm_num) hy).hasDerivAt.comp (0:ℂ)
    (((hasDerivAt_id' (0:ℂ)).add_const 1).add_const 1)
  have a := (((hasDerivAt_id' (0:ℂ)).add_const 1).const_mul 2).mul d₁
  have b := (d₀.add d₂).const_mul (wave30 y)
  have e := a.unique (b.congr_of_eventuallyEq (by
    filter_upwards [Metric.closedBall_mem_nhds (0:ℂ)
      (show 0 < (2*(1/16):ℝ) by norm_num)] with v hv
    exact three_j30 (v:=v) (by linarith [(abs_le.mp (near_zero30 hv)).1]) hy))
  simpa only [Function.comp_apply,mul_one,zero_add] using! e

def zero_radial30 : Radial 1 0 (dj 0) where
  δ y := JJ 0 y - wave30 y*dj 1 y
  first y hy := by simpa using! dj_first (v:=0) (by norm_num) y hy
  second y hy := by
    have hw : HasDerivAt wave30 (↑(4*π:ℝ)) y := by
      simpa only [mul_one] using! ((hasDerivAt_id' y).const_mul (4*π)).ofReal_comp
    have hn := Complex.ofReal_ne_zero.mpr hy.ne'
    have e := three_dj30 hy
    convert! (j_first (v:=0) (by norm_num) y hy).sub
      (hw.mul (dj_first (v:=1) (by norm_num) y hy)) using 1
    rw [step30,zero_add]
    unfold wave30 at *
    push_cast at *
    field_simp
    linear_combination (4*(π:ℂ)*y)*e

end Spec

end Estimate
end MX19
