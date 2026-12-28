import Main70
open Finset Filter
noncomputable section
namespace MX70
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}

open Real MX49 MX52 MX54
variable {i : Shape} {h : ℤ}
theorem tight70 (f : MX66G.Frame H i d) (hi : FloorOK H i) (htight : Tight H) :
    (freq H i d:ℝ) * H ≤ osc H*(Qs d).n*i.n.n := by
  have hp := zero_lt_one.trans f.h
  have hx : 0 < logScale H := log_pos (by linarith [f.h] : (1:ℝ) < 2*H)
  have hs := (div_le_iff₀ (pow_pos hx 20)).mp hi
  have hn : (i.n.n:ℝ) = i.k.n*(i.j:ℝ) := by rw [←Nat.cast_mul]; rfl
  rw [← hn] at hs
  calc
    _ ≤ (freq H i d:ℝ) * (16*(i.m.n*(i.n.n:ℝ))*(logScale H)^20) := by gcongr
    _ = ((freq H i d:ℝ)*i.m.n)*(16*(logScale H)^20)*i.n.n := by ring
    _ ≤ ((Qs d).n*(H:ℝ)^α)*(16*(logScale H)^20)*i.n.n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f.first_info.2.1 (by positivity)) (by positivity)
    _ = (16*(logScale H)^20*(H:ℝ)^α)*(Qs d).n*i.n.n := by ring
    _ ≤ _ := by gcongr; exact htight


theorem jet70 (f : MX66G.Frame H i d) (hg : FloorOK H i) (ht : Tight H) (hr : Regular H)
    (hX : X < 2*H) (hn : i.n.n ≤ n) (hh : h.natAbs ≤ freq H i d) :
    SmoothOne (test1 (Qs d) i.m n X h) (MX50.T H) := by
  have ht' := tight70 f hg ht
  have ho : 0 < MX52.osc H := by
    unfold MX52.osc
    have := zero_lt_one.trans f.h
    positivity
  have hq := (Qs d).pos
  have hn' := i.n.pos.trans_le hn
  have hv : |(h:ℝ)| ≤ freq H i d := by
    exact_mod_cast (show |h| ≤ (freq H i d:ℤ) by rw [←Int.natCast_natAbs];exact_mod_cast hh)
  apply hr
  · have ha : (H:ℝ)^α ≤ MX52.osc H := Real.rpow_le_rpow_of_exponent_le f.h.le
      (by unfold α θ β;norm_num)
    rw [abs_div,abs_div,abs_mul,abs_of_pos ho,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i.m.n),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Qs d).n),div_le_iff₀ ho,div_le_iff₀ (by positivity),mul_comm (i.m.n:ℝ)]
    apply (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)).trans
    apply f.first_info.2.1.trans
    rw [mul_comm (16*MX52.osc H)]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · have hx : (X:ℝ) ≤ 2*H := by exact_mod_cast hX.le
    rw [abs_div,abs_div,abs_div,abs_mul,abs_of_pos ho,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Qs d).n),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),div_le_iff₀ ho,div_le_iff₀ (by positivity),
      div_le_iff₀ (by positivity)]
    apply (mul_le_mul hv hx (by positivity) (by positivity)).trans
    have he := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hn)
      (by positivity : 0 ≤ MX52.osc H*(Qs d).n)
    linarith [show 0 ≤ MX52.osc H*(Qs d).n*n by positivity]
end MX70
