import Frame60
import Checks60
import Range57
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
theorem row_j : (H:ℝ)^(rowZ H i)=J H i :=
  Real.rpow_logb (zero_lt_one.trans f.h) f.h.ne' (by exact_mod_cast f.jp)
theorem row_n : ((N H i).n:ℝ) = (K H i).n*(H:ℝ)^(rowZ H i) := by
  rw [row_j f]
  exact Nat.cast_mul _ _

theorem base_rates :
    (2:ℝ) ≤ T H ∧ ((Qs d).n:ℝ) ≤ (H:ℝ)^2 ∧
    ((Qs d).n:ℝ) ≤ T H*nomQ H ∧ ((K H i).n:ℝ) ≤ nomQ H ∧
    4*((K H i).n:ℝ) ≤ T H*nomK H (rowF f) (rowZ H i) ∧
    ((Qs d).n:ℝ) ≤ (K H i).n*(H:ℝ)^(rowZ H i) ∧
    3*(firstCut H i d:ℝ) ≤ T H*(H:ℝ)^(rowF f) ∧
    (firstCut H i d:ℝ)^2 ≤ T H*(H:ℝ)^(rowZ H i) := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hk := (K H i).pos
  have hj := f.jp
  have hq := (Qs d).pos
  have hu := f.first_info.1
  have ht := f.tiny
  have ha := f.q.2
  have hb := f.Jl
  have hd := f.first_info.2.2.1
  have he := f.Kl
  obtain ⟨_,hf,_,_,hs⟩ := MX57.lengths f.box
  have hy := f.box.hiK
  have hz := f.Jh
  have h₃ : logb H 3 ≤ 2*MX49.ε := by
    have h := logb_le_logb_of_le hh (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤ 2*2)
    rw [logb_mul (by norm_num) (by norm_num)] at h;linarith
  unfold T eps nomQ nomK rowF rowZ
  unfold MX49.ε at *
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←logb_le_iff_le_rpow hh (by norm_num)];linarith
  · rw [←logb_le_logb hh (by positivity) (by positivity),logb_pow,logb_self_eq_one hh]
    norm_num;linarith
  · rw [←Real.rpow_add hp,←logb_le_iff_le_rpow hh (by positivity)];linarith
  · rw [←logb_le_iff_le_rpow hh (by positivity)];linarith [f.Kh]
  · rw [←Real.rpow_add hp,←logb_le_iff_le_rpow hh (by positivity),
      logb_mul (by norm_num) (by positivity),show (4:ℝ)=2*2 by norm_num,logb_mul (by norm_num) (by norm_num)]
    linarith [f.Kh]
  · rw [Real.rpow_logb hp hh.ne' (by positivity),←logb_le_logb hh (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity)]
    linarith
  · rw [←Real.rpow_add hp,←logb_le_iff_le_rpow hh (by positivity),logb_mul (by norm_num) (by positivity)]
    linarith
  · rw [←Real.rpow_add hp,←logb_le_iff_le_rpow hh (by positivity),logb_pow]
    push_cast;linarith

end MX60
