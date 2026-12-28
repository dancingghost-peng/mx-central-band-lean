import Smooth28
import MShift28
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 270000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

theorem arc_joint : Continuous (fun v : ℝ × ℝ => arcF v.1 v.2) := by
  apply continuous_of_dominated (F:=fun v : ℝ × ℝ => angF v.1 v.2)
    (fun _ => ang_meas _ _) _ (show Integrable (fun _ : ℝ => (1:ℝ))
      (volume.restrict (Set.Ioo 0 π)) from integrableOn_const (by simp))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hn := Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
    unfold angF angZ
    simp only [Complex.cpow_def_of_ne_zero hn]
    fun_prop
  · intro v
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [angF,norm_mul,show angZ (2*Complex.I*(v.2:ℂ)) x = angleP v.2 x from rfl,
      angleP_norm _ _ hx.1 hx.2,mul_one,← Complex.ofReal_mul,← Complex.ofReal_cos,
      Complex.norm_real,Real.norm_eq_abs]
    exact Real.abs_cos_le_one _

theorem piece_meas (T : ℝ) : Measurable (fun v : ℝ × ℝ => piece T v.1 v.2) := by
  have hg : Continuous (fun t : ℝ => (Complex.Gamma (ji t))⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous.comp (f:=fun t : ℝ => ji t)
      (by unfold ji;fun_prop)
  have he : Continuous (fun v : ℝ × ℝ => JF v.1 v.2 * baseW T v.2) := by
    have ha : Continuous (fun v : ℝ × ℝ => arcF (argC v.1) v.2) := by
      have h := arc_joint.comp (f:=fun v : ℝ × ℝ => (4*π*Real.exp v.1,v.2)) (by fun_prop)
      simpa only [argC,Function.comp_def,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_exp] using h
    have h0 := (base_cont T).comp (show Continuous (Prod.snd : ℝ × ℝ → ℝ) from continuous_snd)
    have hd : Continuous (fun v : ℝ × ℝ =>
        Jcoef * Complex.exp (((Real.log (2*π):ℂ)+(v.1:ℂ))*(2*Complex.I*(v.2:ℂ)))) := by fun_prop
    exact ((hd.mul (hg.comp continuous_snd)).mul ha).mul h0
  have hl : Measurable (fun v : ℝ × ℝ => (Real.log v.1, v.2)) := by fun_prop
  have u := he.measurable.comp hl
  simpa only [Function.comp_def,piece] using u

def bpair (T y u : ℝ) := (piece T y u + piece T y (-u))/2
def joint (T : ℝ) (s : ℂ) (y u : ℝ) :=
  bpair T y u * Complex.exp (s * (Real.log y:ℂ))/y

theorem joint_meas (T : ℝ) (s : ℂ) :
    Measurable (Function.uncurry (joint T s)) := by
  have a := piece_meas T
  have v : Measurable (fun v : ℝ × ℝ => (v.1,-v.2)) := by fun_prop
  have b := a.comp v
  unfold Function.uncurry joint bpair
  have h : Measurable (fun v : ℝ × ℝ => Complex.exp (s*(Real.log v.1:ℂ))) := by fun_prop
  have d : Measurable (fun v : ℝ × ℝ => (v.1:ℂ)) := by fun_prop
  have u := (((a.add b).div_const (2:ℂ)).mul h).div d
  exact u

end Spec

end Estimate
end MX19
