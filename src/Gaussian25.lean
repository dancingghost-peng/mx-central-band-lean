import Chart25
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


theorem gaussian_scale {T : ℝ} (ht : 1 ≤ T) (t : ℝ) :
    gauss T t ≤ T^83*gauss 1 (t/T) := by
  have hp : 0 < T := by linarith
  have hT : testT T t ≤ T^82*testT 1 (t/T) := by
    simp only [testT,div_one]
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply le_trans (b:= ∏ j ∈ range 41, T^2*((t/T)^2+((j:ℝ)+1/2)^2))
    · apply prod_le_prod (fun _ _ => by positivity)
      intro j _
      rw [mul_add,div_pow,mul_div_cancel₀ _ (by positivity)]
      exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht))
    rw [prod_mul_distrib,prod_const,card_range,← pow_mul]
  unfold gauss
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hT (abs_nonneg _))
    (by positivity : 0 ≤ 2*π^2)).trans
  rw [abs_div,abs_of_pos hp]
  exact le_of_eq (by field_simp)

theorem gauss_nn (T t : ℝ) : 0 ≤ gauss T t :=
  div_nonneg (mul_nonneg (test_nn ..) (abs_nonneg _)) (by positivity)
theorem gaussian_power {T : ℝ} (ht : 1 ≤ T) (h : Integrable (gauss 1)) :
    Integrable (gauss T) ∧ (∫ t, gauss T t) ≤ T^84 * ∫ t, gauss 1 t := by
  have hp : 0 < T := by linarith
  have hi := (h.comp_div hp.ne').const_mul (T^83)
  have hc : Continuous (gauss T) := by unfold gauss testT; fun_prop
  have hg : Integrable (gauss T) := by
    apply hi.mono' hc.aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_of_nonneg (gauss_nn ..)]
    exact gaussian_scale ht t
  refine ⟨hg,(integral_mono hg hi (gaussian_scale ht)).trans ?_⟩
  rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos hp,smul_eq_mul,← mul_assoc]
  exact le_of_eq (by ring)

theorem diagonal_le {T : ℝ} (h : Integrable (gauss T)) :
    diagonalT T ≤ ∫ t, gauss T t := by
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le h
  filter_upwards with t
  have he := test_nn T t
  change ‖MX18.density T t‖ ≤ gauss T t
  rw [MX18.density,Real.norm_eq_abs,abs_div,abs_mul,abs_mul,abs_of_nonneg he,
    abs_of_nonneg (by positivity : 0 ≤ 2*π^2)]
  unfold gauss
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (Real.abs_tanh_lt_one _).le) (by positivity)

def line8 := ∫ t : ℝ, (1+‖t‖)^(-(8:ℝ))
theorem l1_cap {q : ℕ} (f : NewLevel q) : L1 f.m ≤ f.C*line8 := by
  unfold L1 line8
  rw [← integral_const_mul]
  exact integral_mono f.mg.left_int.norm ((integrable_one_add_norm (E:=ℝ)
    (r:=8) (μ:=volume) (by norm_num)).const_mul f.C) f.mg.left_bound

end Estimate
end MX19
