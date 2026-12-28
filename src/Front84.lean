import Geom84

open Finset Filter
noncomputable section
namespace MX84
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
open Real MX52 MX52A
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 22000
variable {H W X d v l : ℕ} {i : Ax × Bool} {hw : 0 < W} {κ : Key}

open MX19.Estimate.Spec MeasureTheory
variable {m : ℕ}
theorem first_ratio {m q : ℕ} (f : Geom84 H i d) (p : Prep H m) (hq : q ≤ 5*(Qs d).n) :
    (1:ℝ)*q/((ms i.1).n*(cutoff84 H i d:ℝ)) ≤ (H:ℝ)^(-gain) := by
  have hh := zero_lt_one.trans f.h
  have hm := (ms i.1).pos
  have hu := f.first_info.1
  have h₁ : (1:ℝ) ≤ cutoff84 H i d := by exact_mod_cast hu
  have h₂ : (Qs d).n*(H:ℝ)^α/(ms i.1).n < (cutoff84 H i d:ℝ)+1 :=
    Nat.lt_floor_add_one _
  have h₃ := (div_lt_iff₀ (by positivity)).mp h₂
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(H:ℝ)^α)
  calc
    _ ≤ 5*((Qs d).n*(H:ℝ)^α) := by
      rw [←mul_assoc,one_mul];gcongr;exact_mod_cast hq
    _ ≤ 10*((ms i.1).n*(cutoff84 H i d:ℝ)) := by
      linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) (ms i.1).n)]
    _ ≤ (H:ℝ)^gain*((ms i.1).n*(cutoff84 H i d:ℝ)) := by gcongr;exact p.2.1
    _ = _ := by rw [mul_right_comm ((H:ℝ)^(-gain)),←rpow_add hh,show -gain+α = gain by unfold gain;ring]

theorem first_fee {q : ℕ} (f : Geom84 H i d) (p : Prep H m) (hl : 0 < q) (hq : q ≤ 5*(Qs d).n) :
    highFee (ms i.1).test q (cutoff84 H i d) m * Z ≤ firstLoss H := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hu := f.first_info.1
  have hl' : (1:ℝ) ≤ q := by exact_mod_cast hl
  have hq' : (q:ℝ) ≤ (H:ℝ)^3 := by
    have hr := (logb_le_iff_le_rpow hh (by exact_mod_cast (Qs d).pos : (0:ℝ)<(Qs d).n)).mp
      (le_trans f.data.q.2 (by unfold ε;norm_num : (1:ℝ)/2+2*ε ≤ 1))
    rw [rpow_one] at hr
    have hb : (4:ℝ) ≤ H := by exact_mod_cast f.big
    have ht : (5:ℝ) ≤ (H:ℝ)^2 := le_trans (by norm_num : (5:ℝ) ≤ 4^2) (by gcongr)
    rw [show (H:ℝ)^3 = (H:ℝ)^2*H by ring]
    apply le_trans (by exact_mod_cast hq : (q:ℝ) ≤ 5*(Qs d).n)
    gcongr
  have he := exact_mass (ms i.1) (m+2)
  have ha := derivMass_nonneg one.test (m+2)
  have hz := Z_nonneg
  have hm : ((ms i.1).n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (ms i.1).pos)
  have hb := fee_nonneg (ms i.1).test (by positivity : 0 < (q:ℝ))
    (by positivity : 0 < (cutoff84 H i d:ℝ)) m
  have hg := first_ratio f p hq
  have hc := p.2.2
  have hn : (10000000000000:ℝ) ≤ m := by exact_mod_cast p.1
  apply le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb hl') hz)
  apply le_trans (telescope (ms i.1).test (L:=1) (Q:=(ms i.1).n) (C:=derivMass one.test (m+2))
    m (by positivity) (by positivity) (by rw [one_pow,mul_one,he]))
  apply le_trans (b:=(H:ℝ)*((H:ℝ)^3)^2*1*1^2*((H:ℝ)^(-gain))^m)
  · gcongr ?_ * ?_^2 * ?_ * _ * ?_^m
  rw [show (H:ℝ)*((H:ℝ)^3)^2*1*1^2 = (H:ℝ)^7 by ring,←rpow_mul_natCast hp.le,
      ←rpow_natCast,←rpow_add hp]
  apply rpow_le_rpow_of_exponent_le hh.le
  unfold gain α;push_cast;linarith

theorem one_osc (f : Geom84 H i d) : 1 ≤ MX52.osc H :=
  Real.one_le_rpow f.h.le (by unfold θ β;norm_num)

theorem tight_room (f : Geom84 H i d) (htight : Tight H) :
    (cutoff84 H i d:ℝ) * H ≤ MX52.osc H*(Qs d).n*(ns i.1 i.2).n := by
  have hp := zero_lt_one.trans f.h
  have hx : 0 < logScale H := log_pos (by linarith [f.h] : (1:ℝ) < 2*H)
  have hs := (div_le_iff₀ (pow_pos hx 20)).mp f.lower.le
  change (H:ℝ) ≤ 16 * ((↑((ms i.1).n * (ns i.1 i.2).n)):ℝ) * _ at hs
  rw [Nat.cast_mul] at hs
  calc
    _ ≤ (cutoff84 H i d:ℝ) * (16*((ms i.1).n*((ns i.1 i.2).n:ℝ))*(logScale H)^20) := by gcongr
    _ = ((cutoff84 H i d:ℝ)*(ms i.1).n)*(16*(logScale H)^20)*(ns i.1 i.2).n := by ring
    _ ≤ ((Qs d).n*(H:ℝ)^α)*(16*(logScale H)^20)*(ns i.1 i.2).n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f.first_info.2.1 (by positivity)) (by positivity)
    _ = (16*(logScale H)^20*(H:ℝ)^α)*(Qs d).n*(ns i.1 i.2).n := by ring
    _ ≤ _ := by gcongr; exact htight
variable {h : ℤ} {x : Two}
theorem actual_test (f : Geom84 H i d) (htight : Tight H) (a : Regular H)
    (hX : X < 2*H) (hx : x ∈ (cell H X i.1 i.2 l hw κ).image inn)
    (hl : h.natAbs ≤ cutoff84 H i d) :
    SmoothOne (test1 (Qs d) (ms i.1) (times x) X h) (T H) := by
  apply a
  all_goals
    let q := ((Qs d).n:ℝ)
    let b := (times x:ℝ)
    have ht := one_osc f
    have hp : 0 < MX52.osc H := by linarith
    have hq : 0 < q := by unfold q;exact_mod_cast (Qs d).pos
    have hl' : |(h:ℝ)| ≤ cutoff84 H i d := by exact_mod_cast (show |h| ≤ (cutoff84 H i d:ℤ) by rw [←Int.natCast_natAbs];exact_mod_cast hl)
    have hb : 0 < b := by unfold b;exact_mod_cast (Nat.zero_lt_one.trans (live_large hx).1)
    have hv : ((ns i.1 i.2).n:ℝ) ≤ 2*b := by
      have he := (mem_Icc.mp (inner_span hx).1.1).1
      unfold b;exact_mod_cast (show (ns i.1 i.2).n ≤ 2*times x by omega)
  · change |((ms i.1).n*h/q)/MX52.osc H| ≤ 16
    have hα : (H:ℝ)^α ≤ MX52.osc H := Real.rpow_le_rpow_of_exponent_le f.h.le
      (by unfold α θ β;norm_num)
    rw [abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hq,abs_of_nonneg (Nat.cast_nonneg _),
      div_le_iff₀ hp,div_le_iff₀ hq,mul_comm ((ms i.1).n:ℝ)]
    apply (mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg _)).trans
    apply f.first_info.2.1.trans
    rw [mul_comm (16*MX52.osc H)]
    exact mul_le_mul_of_nonneg_left (by linarith) hq.le
  · change |(h*X/q/b)/MX52.osc H| ≤ 16
    have hx : (X:ℝ) ≤ 2*H := by exact_mod_cast hX.le
    rw [abs_div,abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hb,abs_of_pos hq,
      show |(X:ℝ)| = (X:ℝ) from abs_of_nonneg (Nat.cast_nonneg X),div_le_iff₀ hp,div_le_iff₀ hb,div_le_iff₀ hq]
    apply (mul_le_mul hl' hx (by positivity) (by positivity)).trans
    have hh := tight_room f htight
    change _ ≤ MX52.osc H*q*(ns i.1 i.2).n at hh
    linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ MX52.osc H*q),
      show 0 ≤ MX52.osc H*q*b by positivity]

end MX84

