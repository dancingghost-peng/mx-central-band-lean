import Box71
open Finset Filter
noncomputable section
namespace MX71
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}
open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {u : Bool} {h : ℤ} {t z : UVJ}

def Plenty (H : ℕ) (D : ℝ) := 80*D*2^400 ≤ Real.log H^199

theorem plenties (D : ℝ) : ∀ᶠ H : ℕ in atTop, Plenty H D := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (80*D*2^400)),ht.eventually
    (eventually_ge_atTop 1)] with H h h₁
  exact h.trans (le_self_pow₀ h₁ (by decide : 199 ≠ 0))

set_option exponentiation.threshold 550 in
theorem scaleCost (f : Frame H i d) {D : ℝ} (hd : 0 ≤ D) (paid : Plenty H D)
    (hc : 0 < poly H 1200) (hl : 2*(poly H 1200:ℝ) ≤ speed H) :
    2*((Qs d).n:ℝ)*i.m.n*(40*log (poly H 1200))*
      (D*MX69.V i d/log H^600) ≤ MX55.size H 200 ^ 2 := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have h₁ := log_pos hh
  have h₂ : (2:ℝ) ≤ H := by exact_mod_cast (show 2 ≤ H by have := f.big;omega)
  have h₃ : (poly H 1200:ℝ) ≤ H := by
    have h : speed H ≤ (H:ℝ) := (rpow_le_rpow_of_exponent_le hh.le
      (by norm_num : (1/1000000000:ℝ) ≤ 1)).trans_eq (rpow_one _)
    linarith
  have h₄ := Real.log_le_log (by positivity) h₃
  have h₅ : logScale H ≤ 2*log H := by
    rw [logScale,log_mul (by norm_num) hp.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) h₂]
  have h₆ : 0 < logScale H := Real.log_pos (by linarith : (1:ℝ)<2*H)
  have hq := (Qs d).pos
  have hn : (i.m.n:ℝ)*i.n.n ≤ H := by exact_mod_cast f.vol
  have hv : 0 ≤ MX69.V i d := by unfold MX69.V;positivity
  calc
    _ ≤ 2*((Qs d).n:ℝ)*i.m.n*(40*log H)*(D*MX69.V i d/log H^600) := by gcongr
    _ = 80*D*((i.m.n:ℝ)*i.n.n)^2 / log H^599 := by
      rw [MX69.V,show 600=599+1 by decide,pow_succ]
      field_simp
      ring
    _ ≤ 80*D*(H:ℝ)^2 / log H^599 := by gcongr
    _ ≤ _ := by
      rw [MX55.size,div_pow,←pow_mul,div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ 80*D*(H:ℝ)^2*(2*log H)^400 := by gcongr
        _ = (H:ℝ)^2*(80*D*2^400*log H^400) := by rw [mul_pow];ring
        _ ≤ (H:ℝ)^2*(log H^199*log H^400) := by gcongr; exact paid
        _ = _ := by rw [←pow_add]
end MX71
