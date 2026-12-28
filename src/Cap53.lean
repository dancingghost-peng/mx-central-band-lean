import Room53
import Residual53
import Paired53
open Finset Filter
noncomputable section
namespace MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX50 MX52A
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}

theorem arithmetic (a : Room H) :
    3*bowl (25*H)+250*(H:ℝ) ≤ (H:ℝ)*(logScale H)^9 := by
  have hh := a.big
  have hp : (1:ℝ) ≤ 25*H := by exact_mod_cast (by omega : 1 ≤ 25*H)
  have hn := log_nonneg hp
  have hl := a.oneL
  have hc := pow_le_pow_left₀ (by linarith : 0 ≤ 1+log (25*(H:ℝ))) a.scale 4
  rw [←pow_mul,show 2*4 = (8:ℕ) by decide] at hc
  have hv := one_le_pow₀ hl (n:=8)
  have he : 75*(1+log (25*(H:ℝ)))^4 + 250 ≤ (logScale H)^9 := by
    rw [pow_succ (logScale H) 8]
    linarith only [hc,hv,mul_le_mul_of_nonneg_left a.large (by positivity : 0 ≤ (logScale H)^8)]
  unfold bowl
  push_cast
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) H)]

def nearCap (H i d : ℕ) := (H:ℝ)*rate H i d/(logScale H)^390
theorem fee_le (f : Frame H i d) (a : Room H) (hd : 400 ≤ D) (hr : R ≤ radius H i d D) :
    fee H R ≤ nearCap H i d := by
  have hl := a.pos
  have ht := radius_bound f a hd hr
  have hb : 3*B^2 ≤ logScale H := by linarith [a.mul,sq_nonneg B]
  have hu := arithmetic a
  have hp := zero_le_one.trans bp
  unfold nearCap fee
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (logScale H)^10)
  calc
    _ ≤ (B*(2*(R:ℝ)+1)) * (B * ((H:ℝ)*(logScale H)^9)) * (logScale H)^390 * (logScale H)^10 := by gcongr
    _ = (H:ℝ)*(logScale H)^9 * B^2 * ((2*(R:ℝ)+1)*(logScale H)^400) := by ring
    _ ≤ (H:ℝ)*(logScale H)^9 * B^2 * (3*rate H i d) := by gcongr
    _ = (H:ℝ)*rate H i d*(logScale H)^9 * (3*B^2) := by ring
    _ ≤ (H:ℝ)*rate H i d*(logScale H)^9 * logScale H := by have := rpos H i d;gcongr
    _ = _ := by ring

theorem bill_le (f : Frame H i d) (a : Room H) (hX : X < 2*H)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (hd : 400 ≤ D) :
    |billRest H i hw X κ hq d D - bill53 H i hw X κ hq d| ≤ nearCap H i d := by
  unfold billRest bill53
  dsimp only
  rw [add_sub_cancel_left,abs_of_nonneg (norm_nonneg _)]
  exact (paired_le f hX hw κ hq _).trans (fee_le f a hd le_rfl)
end MX53
