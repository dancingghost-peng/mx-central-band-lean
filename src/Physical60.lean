import Census60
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

namespace Lane
variable (s : Lane) {H : ℕ}
theorem width_control (h : 1 ≤ (H:ℝ)) (hy : s.Y ≤ s.C)
    (v : 5*(H:ℝ)^(2/1000000000:ℝ)+1 ≤ window H) :
    s.Y*(s.cut H:ℝ)/s.C ≤ window H := by
  have hp := zero_lt_one.trans_le h
  have hc := s.posC
  have hz := s.posY
  apply le_trans _ v
  have ht : (s.cut H:ℝ) < 5*s.C/s.Y*(H:ℝ)^(2/1000000000:ℝ)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [div_le_iff₀ hc]
  apply (mul_le_mul_of_nonneg_left ht.le hz.le).trans
  rw [mul_add, mul_one, ←mul_assoc,show s.Y*(5*s.C/s.Y)=5*s.C by field_simp]
  linarith

theorem fit_bottom (h : 4*s.C^2*s.B ≤ (H:ℝ)^16) :
    ((s.ξ (1/2))^2)⁻¹ ≤ (H:ℝ)^16 := by
  have hp := s.posC
  have hb : 0 < (s.B:ℝ) := by exact_mod_cast s.hb
  have hz : 1/2 ≤ s.Z := base_half _
  have ha : (1:ℝ) ≤ s.A := by exact_mod_cast s.ha
  have ha' : 0 < (s.A:ℝ) := by linarith
  have hz' := s.label_band.1
  change (((Real.sqrt (s.A*s.Z*(1/2:ℝ))/s.C)/Real.sqrt s.B)^2)⁻¹ ≤ _
  rw [div_pow,div_pow,Real.sq_sqrt hb.le,Real.sq_sqrt (by positivity)]
  apply le_trans _ h
  have he := mul_le_mul ha hz (by norm_num) ha'.le
  rw [inv_div]
  field_simp
  linarith

theorem fit_top (h : 80*π*Real.sqrt ((s.A:ℝ)*s.Z*window H/(s.C*s.B*s.Y)) ≤ slack eps H)
    (v : s.Y*(s.cut H:ℝ)/s.C ≤ window H) :
    80*π*s.ξ (s.cut H) ≤ slack eps H := by
  have hb : 0 < (s.B:ℝ) := by exact_mod_cast s.hb
  have hp := s.posC
  have hy := s.posY
  have hz := s.label_band.1
  have hW : 0 ≤ window H := by unfold window;positivity
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change Real.sqrt (s.A*s.Z*(s.cut H:ℝ))/s.C/Real.sqrt s.B ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,div_pow,Real.sq_sqrt hb.le,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  apply le_trans (b:=(s.A:ℝ)*s.Z*(s.Y*(s.cut H:ℝ)/s.C)/(s.C*s.B*s.Y))
  · exact le_of_eq (by field_simp)
  · gcongr
end Lane

end MX60
