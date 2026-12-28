import Growth60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

open MX48
variable {H i d W R X : ℕ} (f : MX57.Frame H i d)

include f
theorem pulse60 : ((M H i).n:ℝ)*firstCut H i d/(Qs d).n ≤ speed H := by
  have hq := (Qs d).pos
  rw [div_le_iff₀ (by positivity),mul_comm,mul_comm (speed H)]
  apply f.first_info.2.1.trans
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le f.h.le (by unfold MX49.α;norm_num))
    (by positivity)

theorem phase60 (h : Large H) (hi : MX57.Good H i) (hX : X < 2*H) :
    (firstCut H i d:ℝ)*X/(Qs d).n/((K H i).n*(H:ℝ)^(rowZ H i)) ≤ speed H := by
  have hh := f.h
  have hm := (M H i).pos
  have hn := (N H i).pos
  have hq := (Qs d).pos
  have hx : (X:ℝ) ≤ 2*H := by exact_mod_cast hX.le
  have hl : 0 < logScale H := Real.log_pos (by linarith : 1 < 2*(H:ℝ))
  have he := MX57.scale_table hi
  rw [div_le_iff₀ (by positivity)] at he
  have hv : (H:ℝ) ≤ 16*((M H i).n*(N H i).n:ℝ)*(logScale H)^20 := by
    exact_mod_cast (show (H:ℝ) ≤ 16*((M H i).n*((K H i).n*J H i:ℝ))*(logScale H)^20 from he)
  rw [←row_n f,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((M H i).n:ℝ))
  calc
    _ = ((firstCut H i d:ℝ)*(M H i).n)*X := by ring
    _ ≤ ((Qs d).n*(H:ℝ)^MX49.α)*(2*(16*((M H i).n*(N H i).n:ℝ)*(logScale H)^20)) :=
      mul_le_mul f.first_info.2.1 (hx.trans (by gcongr)) (by positivity) (by positivity)
    _ = ((M H i).n:ℝ)*((32*(logScale H)^20*(H:ℝ)^MX49.α)*(N H i).n*(Qs d).n) := by ring
    _ ≤ _ := by have := h.logs;gcongr

end MX60
