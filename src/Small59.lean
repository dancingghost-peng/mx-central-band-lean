import Block59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {H : ℕ} {δ T J g Q U X Z Z₀ F Y G A B C L α : ℝ}

theorem damp (hz : 0 < Z) (hx : 0 < X) (hb : α ≤ 1) (he : Z ≤ X) :
    Z*(X/Z)^α ≤ X := by
  have ho : 1 ≤ X/Z := (le_div_iff₀ hz).mpr (by rwa [one_mul])
  have hh := Real.rpow_le_rpow_of_exponent_le ho hb
  rw [Real.rpow_one] at hh
  exact (mul_le_mul_of_nonneg_left hh hz.le).trans (le_of_eq (by field_simp))

theorem small_det (hZ : 0 < Z) (hU : 1 ≤ U) (hJ : 0 < J)
    (hs : 0 < Z₀) (hT : 1 ≤ T) (hg : 0 < g) (h₀ : Z₀ ≤ U*J) (h₁ : Z ≤ T*Z₀)
    (ha : G ≤ 20*T^2*g*Z)
    (hb : G ≤ 72*T*g*(U+U^2*(Z/Z₀))) :
    G*(Z₀/Z)^(7/32:ℝ) ≤ 72*T^2*g*(U*J^(7/32:ℝ)+U^2) := by
  have ht := zero_lt_one.trans_le hT
  have hu := zero_lt_one.trans_le hU
  by_cases he : Z ≤ U
  · have hd : Z*(Z₀/Z)^(7/32:ℝ) ≤ U*J^(7/32:ℝ) := by
      calc
        _ ≤ Z*(U*J/Z)^(7/32:ℝ) := by gcongr
        _ = Z*(U/Z)^(7/32:ℝ)*J^(7/32:ℝ) := by
          rw [show U*J/Z=U/Z*J by ring, Real.mul_rpow (by positivity) hJ.le,mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (damp hZ hu (by norm_num) he) (by positivity)
    apply (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (Z₀/Z)^(7/32:ℝ))).trans
    rw [mul_assoc]
    gcongr
    · norm_num
    · exact hd.trans (le_add_of_nonneg_right (sq_nonneg _))
  have hx : Z₀/Z ≤ J := (div_le_iff₀ hZ).mpr (by nlinarith)
  have hy : (Z/Z₀)*(Z₀/Z)^(7/32:ℝ) ≤ T := by
    rcases le_total Z Z₀ with h|h
    · have hd := damp hZ hs (by norm_num : (7/32:ℝ) ≤ 1) h
      rw [div_mul_eq_mul_div,div_le_iff₀ hs]
      exact hd.trans (le_mul_of_one_le_left hs.le hT)
    · have hw : (Z₀/Z)^(7/32:ℝ) ≤ 1 := Real.rpow_le_one (by positivity)
        ((div_le_one hZ).mpr h) (by norm_num)
      exact (mul_le_of_le_one_right (by positivity) hw).trans ((div_le_iff₀ hs).mpr h₁)
  have hv : U*(Z₀/Z)^(7/32:ℝ) ≤ U*J^(7/32:ℝ) := by gcongr
  apply (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (Z₀/Z)^(7/32:ℝ))).trans
  rw [mul_assoc,add_mul,mul_assoc (U^2)]
  apply le_trans (b:=72*T*g*(U*J^(7/32:ℝ)+U^2*T))
  · gcongr
  have hl : 0 ≤ 72*T*g*(U*J^(7/32:ℝ))*(T-1) := by
    have : 0 ≤ T-1 := by linarith
    positivity
  linarith only [hl]

end MX59
