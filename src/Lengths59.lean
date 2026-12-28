import Bill59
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

theorem length_bound {K N P S : ℝ} (ht : 1 ≤ T) (hb : 0 < B)
    (hp : 0 < P) (hz : 0 < Z) (hc : 0 < C) (hn : 0 < N) (hf : 0 < F) (hy : 0 < Y)
    (hg : 0 < g) (hG : 0 ≤ G) (hs : 0 ≤ S) (hj : 0 < J) (hk : 0 < K) (hq : 0 < Q)
    (hm : Y*F/C ≤ T) (hS : S ≤ 2*F) (hB : B ≤ T) (hZ : 1+Z/P ≤ T)
    (hY : Y ≤ T*Q) (hK : C/N ≤ Q) (hP : C*g ≤ T*K*J^2) :
    Y*Real.sqrt B*Real.sqrt ((1+Z/P)*G*((1+F/N)*S)) ≤
    Real.sqrt (Y*F/C)*(2*T^2*Real.sqrt (Q*K)*J/Real.sqrt g)*Real.sqrt G := by
  let u := Y*F/C
  have hu : 0 < u := by unfold u;positivity
  have hT := zero_lt_one.trans_le ht
  have hv : Y+u*(C/N) ≤ 2*T*Q := by
    have ha := mul_le_mul hm hK (by positivity) hT.le
    change Y+Y*F/C*(C/N) ≤ _
    linarith
  have he : Y^2*B*((1+Z/P)*G*((1+F/N)*S)) ≤
      u*(2*T^2)^2*(Q*K)*J^2/g*G := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hg]
    calc
      _ ≤ Y^2*T*(T*G*((1+F/N)*(2*F)))*g := by gcongr
      _ = 2*T^2*G*u*(C*g)*(Y+u*(C/N)) := by unfold u; field_simp
      _ ≤ 2*T^2*G*u*(T*K*J^2)*(2*T*Q) := by gcongr
      _ = _ := by ring
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow,div_pow,Real.sq_sqrt hb.le,Real.sq_sqrt hg.le,Real.sq_sqrt hG,
    Real.sq_sqrt (show 0 ≤ (1+Z/P)*G*((1+F/N)*S) by positivity),
    Real.sq_sqrt (show 0 ≤ Y*F/C by positivity),Real.sq_sqrt (show 0 ≤ Q*K by positivity)]
  unfold u at he
  exact he.trans (le_of_eq (by ring))

theorem root_gain (ht : 1 ≤ T) (hl : 0 < g) (hz : 0 < Z)
    (hs : 0 < Z₀) (hG : 0 ≤ G) (hj : 0 < J) (hu : 0 < U)
    (he : G*(Z₀/Z)^(7/32:ℝ) ≤ 72*T^2*g*(U*J^(7/32:ℝ)+U^2)) :
    Real.sqrt G*(Z₀/Z)^(7/64:ℝ) ≤
      9*T*Real.sqrt g*(U+Real.sqrt U*J^(7/64:ℝ)) := by
  have hp := zero_lt_one.trans_le ht
  have e {x : ℝ} (h : 0 ≤ x) : (x^(7/64:ℝ))^2 = x^(7/32:ℝ) := by
    rw [←Real.rpow_mul_natCast h];norm_num
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hG,e (by positivity)]
  apply he.trans
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hl.le,add_sq,mul_pow,Real.sq_sqrt hu.le,e hj.le]
  have hh : 0 ≤ T^2*g*(U*J^(7/32:ℝ)+U^2) := by positivity
  have hc : 0 ≤ T^2*g*U*Real.sqrt U*J^(7/64:ℝ) := by positivity
  linarith only [hh,hc]

end MX59
