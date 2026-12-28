import Pole28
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

variable {α : Type} {r : α → ℝ} {S : Set α} {f g : α → ℂ}
def fading (x : ℝ) := Real.exp (-|x|)
theorem fading_int : Integrable fading := by
  rw [← integrableOn_univ,← (Set.Iic_union_Ioi : Set.Iic (0:ℝ) ∪ Set.Ioi 0 = Set.univ), integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ)<1) 0).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp [fading,abs_of_nonpos (Set.mem_Iic.mp hx)]
  · apply (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) 0).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [fading,abs_of_pos (Set.mem_Ioi.mp hx)]

theorem slow_reg (hz : ∀ z ∈ S, zone (g z)) (h : ∀ z ∈ S, (g z).re = r z) :
    Slow r S (fun z => reg (g z)) := by
  have p := slow_gamma (r:=r) (by norm_num : (0:ℝ)<30) (b:=52)
    (f:=fun z => plusV (g z)+41) fun z e => (reg_args (hz z e)).1
  have q := slow_gamma (r:=r) (by norm_num : (0:ℝ)<30) (b:=52)
    (f:=fun z => minusV (g z)+41) fun z e => (reg_args (hz z e)).2
  have h1 : Slow r S g := by
    apply slow_linear (A:=10) (B:=1)
    intro z e
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [h z e];linarith [show |(g z).im| ≤ 10 from hz z e]
  simpa only [reg,div_eq_mul_inv] using ((p.mul q).mul (slow_const (π:ℂ)⁻¹)).mul h1

theorem cool {T : ℝ} (ht : 1 ≤ T)
    (hz : ∀ z ∈ S, zone (g z)) (h : ∀ z ∈ S, (g z).re = r z)
    (hf : Slow r S f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ‖f z * baseW T (g z)‖ ≤ C*fading (r z) := by
  obtain ⟨C,b,hC,hb,u⟩ := hf.mul (slow_reg hz h)
  refine ⟨C*Real.exp (100+((b+1)*T)^2),by positivity,fun z e => ?_⟩
  rw [baseW,mul_left_comm (f z),norm_mul,heatW,Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_left (u z e) (by positivity)).trans
  rw [mul_left_comm,← Real.exp_add,mul_assoc C,fading,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
  have hp : 0 < T := by linarith
  have he : |(g z).im/T| ≤ 10 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp];linarith [show |(g z).im| ≤ 10 from hz z e]
  have ee : ((g z).im/T)^2 ≤ (10:ℝ)^2 := sq_le_sq.mpr (by simpa)
  have hr : (b+1)*T*(|r z|/T)=(b+1)*|r z| := by field_simp
  have sq := sq_nonneg ((b+1)*T-|r z|/T)
  rw [sub_sq,div_pow,sq_abs,← div_pow] at sq
  simp only [Complex.neg_re,pow_two,Complex.mul_re,Complex.div_ofReal_re,Complex.div_ofReal_im,h z e]
  nlinarith [sq_nonneg ((b+1)*T),sq_nonneg (r z/T)]

end Spec

end Estimate
end MX19
