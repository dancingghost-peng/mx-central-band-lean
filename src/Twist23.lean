import Param23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open scoped SchwartzMap RealInnerProductSpace


theorem mod_fourier (p : Test) (a t : ℝ) :
    𝓕 (modulate p a).f t = 𝓕 p.f (t-a) := by
  simp only [Real.fourier_real_eq,Circle.smul_def,smul_eq_mul,modulate,osc23]
  apply integral_congr_ae
  filter_upwards with x
  rw [show -(x*(t-a)) = -(x*t)+a*x by ring,AddChar.map_add_eq_mul,Circle.coe_mul]
  ring

theorem twist_both (p : Test) {Y : ℝ} (hy : 0 < Y) (r : ℕ) (a : ℤ) (w t : ℝ) :
    twistR (rightTwist (axisWeight p Y r a) w) t =
      axisWeight (pshift p Y (2*w+t)) Y r a := by
  rw [← twist_axis p hy]
  funext l
  simp only [twistR,rightTwist,chi,osc23]
  rw [mul_assoc,← star_mul,← Circle.coe_mul,← AddChar.map_add_eq_mul]
  congr 4
  ring

def lineMass (p : Test) (m : ℕ) := ∫ t : ℝ, ‖𝓕 p.f t‖ * (1+|t|)^m

theorem line_int (p : Test) (m : ℕ) :
    Integrable (fun t : ℝ => ‖𝓕 p.f t‖ * (1+|t|)^m) := by
  have h := integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=2) (by norm_num)
  have he : Integrable (fun t : ℝ => ((1+‖t‖)^2)⁻¹) := by
    convert h using 1
    funext t
    rw [Real.rpow_neg (by positivity),Real.rpow_ofNat]
  apply (he.const_mul (sobCost p.sch (m+2))).mono'
  · have hc : Continuous (𝓕 p.f) := (𝓕 p.sch).continuous
    exact (hc.norm.mul ((continuous_const.add continuous_abs).pow m)).aestronglyMeasurable
  filter_upwards with t
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ (1+|t|)^m)]
  have hq := smooth_decay p.sch (m+2) t
  rw [Real.norm_eq_abs,pow_add] at hq
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact (le_of_eq (by ring : _ = ((1+|t|)^m*(1+|t|)^2)*‖𝓕 p.f t‖)).trans hq

def poly23 (p : Test) (m : ℕ) (w : Plane) (t : ℝ) :=
  ‖𝓕 (modulate p (w 0)).f t‖ * (1+|t|+|2*w 1+t|)^m

theorem poly_int (p : Test) (m : ℕ) (w : Plane) :
    Integrable (poly23 p m w) ∧
      (∫ t : ℝ, poly23 p m w t) ≤ 4^m*lineMass p m*(1+‖w‖)^m := by
  let B := (4*(1+‖w‖))^m
  let g := fun t : ℝ => ‖𝓕 p.f t‖ * (1+|t|)^m
  have hg : Integrable g := line_int p m
  have hi : Integrable (fun t : ℝ => g (t-w 0)*B) := (hg.comp_sub_right _).mul_const _
  have hu (t : ℝ) : poly23 p m w t ≤ g (t-w 0)*B := by
    unfold poly23 g B
    rw [mod_fourier,mul_assoc,← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    have ha := abs_add_le (2*w 1) t
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ha
    have hb := abs_add_le (t-w 0) (w 0)
    rw [sub_add_cancel] at hb
    linarith [abs_nonneg (t-w 0),coord_le w 0,coord_le w 1,mul_nonneg (abs_nonneg (t-w 0)) (norm_nonneg w)]
  have hf : Integrable (poly23 p m w) := by
    apply hi.mono'
    · have hc : Continuous (𝓕 (modulate p (w 0)).f) := (𝓕 (modulate p (w 0)).sch).continuous
      apply Continuous.aestronglyMeasurable
      unfold poly23
      fun_prop
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ poly23 p m w t by unfold poly23; positivity)]
    exact hu t
  refine ⟨hf,(integral_mono hf hi hu).trans ?_⟩
  rw [integral_mul_const,integral_sub_right_eq_self]
  change lineMass p m * (4*(1+‖w‖))^m ≤ _
  rw [mul_pow]
  exact le_of_eq (by ring)
end MX19
