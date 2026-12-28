import Phase54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
open MX52 MX52A

variable {n q : ℕ} {x : Two} {h : ℤ}
theorem actual_test (f : Frame H i d) (hi : i ∈ indices H) (htight : Tight H) (a : Regular H)
    (hX : X < 2*H) (hx : x ∈ (cell H i hw X κ).image inn)
    (hl : h.natAbs ≤ firstCut H i d) :
    SmoothOne (test1 (Qs d) (M H i) (times x) X h) (T H) := by
  apply a
  all_goals
    let q := ((Qs d).n:ℝ)
    let b := (times x:ℝ)
    have ht := one_osc f
    have hp : 0 < MX52.osc H := by linarith
    have hq : 0 < q := by unfold q;exact_mod_cast (Qs d).pos
    have hl' : |(h:ℝ)| ≤ firstCut H i d := by exact_mod_cast (show |h| ≤ (firstCut H i d:ℤ) by rw [←Int.natCast_natAbs];exact_mod_cast hl)
    have hb : 0 < b := by unfold b;exact_mod_cast (Nat.zero_lt_one.trans (live hx).1)
    have hv : ((N H i).n:ℝ) ≤ 2*b := by
      have he := (mem_Icc.mp (live hx).2.2.2).1
      unfold b;exact_mod_cast (show (N H i).n ≤ 2*times x by omega)
  · change |((M H i).n*h/q)/MX52.osc H| ≤ 16
    have hα : (H:ℝ)^α ≤ MX52.osc H := Real.rpow_le_rpow_of_exponent_le f.h.le
      (by unfold α θ β;norm_num)
    rw [abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hq,abs_of_nonneg (Nat.cast_nonneg _),
      div_le_iff₀ hp,div_le_iff₀ hq,mul_comm ((M H i).n:ℝ)]
    apply (mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg _)).trans
    apply f.first_info.2.1.trans
    rw [mul_comm (16*MX52.osc H)]
    exact mul_le_mul_of_nonneg_left (by linarith) hq.le
  · change |(h*X/q/b)/MX52.osc H| ≤ 16
    have hx : (X:ℝ) ≤ 2*H := by exact_mod_cast hX.le
    rw [abs_div,abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hb,abs_of_pos hq,
      show |(X:ℝ)| = (X:ℝ) from abs_of_nonneg (Nat.cast_nonneg X),div_le_iff₀ hp,div_le_iff₀ hb,div_le_iff₀ hq]
    apply (mul_le_mul hl' hx (by positivity) (by positivity)).trans
    have hh := tight_room f hi htight
    change _ ≤ MX52.osc H*q*(N H i).n at hh
    linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ MX52.osc H*q),
      show 0 ≤ MX52.osc H*q*b by positivity]
end MX54
