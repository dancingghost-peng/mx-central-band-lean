import Small59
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

theorem gain {u : ℝ} (hu : 0 < u) (ht : 1 ≤ T) (hm : u ≤ T) :
    Real.sqrt u ≤ T*u^(7/64:ℝ) := by
  have hw : u^(1/2-7/64:ℝ) ≤ T := by
    apply (Real.rpow_le_rpow hu.le hm (by norm_num : (0:ℝ) ≤ 1/2-7/64)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (1/2-7/64:ℝ) ≤ 1)
  exact le_trans (le_of_eq (by rw [←Real.rpow_add hu,sub_add_cancel,Real.sqrt_eq_rpow]))
    (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ u^(7/64:ℝ)))

theorem joint {u R : ℝ} (ht : 1 ≤ T) (hu : 0 < u) (hm : u ≤ T)
    (ha : 0 < A) (hr : 0 ≤ R) (hx : 0 < X) (hz : 0 < Z) (hs : 0 < Z₀)
    (h₁ : A*u ≤ T^3*X*(Z₀/Z)) (h₂ : A*R*u ≤ T^3*X*(Z₀/Z)) :
    A^(7/64:ℝ)*(1+R^(7/64:ℝ))*Real.sqrt u ≤
      2*T^4*X^(7/64:ℝ)*(Z₀/Z)^(7/64:ℝ) := by
  have hp := zero_lt_one.trans_le ht
  have h (a : ℝ) (hh : 0 ≤ a) (he : a*u ≤ T^3*X*(Z₀/Z)) :
      a^(7/64:ℝ)*Real.sqrt u ≤ T^4*X^(7/64:ℝ)*(Z₀/Z)^(7/64:ℝ) := by
    apply (mul_le_mul_of_nonneg_left (gain hu ht hm)
      (by positivity : 0 ≤ a^(7/64:ℝ))).trans
    rw [mul_left_comm,←Real.mul_rpow hh hu.le]
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) he
      (by norm_num : (0:ℝ) ≤ 7/64)) hp.le).trans
    rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) hx.le]
    have hT : (T^3)^(7/64:ℝ) ≤ T^3 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ ht (n:=3))
        (by norm_num : (7/64:ℝ) ≤ 1)
    apply le_trans (b:=T*(T^3*X^(7/64:ℝ)*(Z₀/Z)^(7/64:ℝ)))
    · gcongr
    exact le_of_eq (by ring)
  rw [mul_add,mul_one,add_mul,←Real.mul_rpow ha.le hr]
  linarith only [h A ha.le h₁,h (A*R) (by positivity) h₂]

theorem center_gain (ht : 1 ≤ T) (ha : 0 < A) (hb : 0 < B)
    (hx : 0 < X) (hz : 0 < Z) (hs : 0 < Z₀) (hc : 0 < C) (hf : 0 < F) (hy : 0 < Y)
    (hm : Y*F/C ≤ T) (hA : A ≤ T*X) (hZ : Z ≤ T*Z₀) (hcY : C*B*Y ≤ T^3*X*Z₀) :
    let ξ := (Real.sqrt (A*Z*F)/C) / Real.sqrt B
    A^(7/64:ℝ)*(1+((ξ^2)⁻¹)^(7/64:ℝ))*Real.sqrt (Y*F/C) ≤
      2*T^4*X^(7/64:ℝ)*(Z₀/Z)^(7/64:ℝ) := by
  intro ξ
  have ht' := zero_lt_one.trans_le ht
  apply joint ht (by positivity) hm ha (by positivity) hx hz hs
  · rw [←mul_div_assoc (T^3*X),le_div_iff₀ hz]
    apply le_trans (b:=(T*X)*T*(T*Z₀))
    · gcongr
    exact le_of_eq (by ring)
  · unfold ξ
    rw [div_pow,div_pow,Real.sq_sqrt hb.le,Real.sq_sqrt (by positivity)]
    have e : A*(A*Z*F/C^2/B)⁻¹*(Y*F/C) = C*B*Y/Z := by field_simp
    rw [e,←mul_div_assoc]
    exact div_le_div_of_nonneg_right hcY hz.le

end MX59
