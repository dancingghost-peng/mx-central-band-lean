import Residual52
import Bound52
open Finset Filter
noncomputable section
namespace MX52A
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50 MX52
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}

def LogRoom (H : ℕ) := (Nat.log 2 (2*H):ℝ)+1 ≤ T H
theorem logs : ∀ᶠ H in atTop, LogRoom H := by
  filter_upwards [growth 1 (2/log 2+1),eventually_ge_atTop 2,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with H ht hh h
  change 1 ≤ log H at h
  rw [pow_one] at ht
  have hx : (2:ℝ) ≤ H := by exact_mod_cast hh
  have hc : 0 < log 2 := log_pos (by norm_num)
  apply le_trans _ ht
  rw [←natFloor_logb_natCast]
  push_cast
  have hv := Nat.floor_le (show 0 ≤ logb 2 (2*(H:ℝ)) from logb_nonneg (by norm_num) (by linarith))
  have hl : log (2*(H:ℝ)) ≤ 2*log H := by
    rw [log_mul (by norm_num) (by linarith)];linarith [log_le_log (by norm_num : (0:ℝ)<2) hx]
  have hs := div_le_div_of_nonneg_right hl hc.le
  unfold logb at hv ⊢
  simp only [div_eq_mul_inv] at hv hs ⊢
  linarith

def specRow (H i d : ℕ) := (2*T H)*(MX50.factor H i d *
    (T H*(24*(Qs d).n*((K H i).n*(H:ℝ)^(-(1/126:ℝ))))))

theorem spec_nonneg (H i d : ℕ) : 0 ≤ specRow H i d := by
  unfold specRow MX50.factor T;positivity

def Save (H i d : ℕ) := (H:ℝ)^(bOf H i d-1/125) ≤ (K H i).n*(H:ℝ)^(-(1/126:ℝ))

theorem support (f : Frame H i d) (hi : i ∈ indices H) (hu : LogRoom H) (hs : Save H i d)
    (hx : H ≤ X) (hX : X < 2*H)
    (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n) (D j v : ℕ)
    (he : specOnly H i X d D (bOf H i d) r j v ≠ 0) :
    j ≠ v ∧ r ∣ (j:ℤ)-v ∧
    |specOnly H i X d D (bOf H i d) r j v| ≤ specRow H i d := by
  unfold specOnly at *
  dsimp only at he ⊢
  split at he
  · rename_i a
    refine ⟨a.diff,a.div,?_⟩
    rw [if_pos a,sum_const,nsmul_eq_mul,abs_of_nonneg (by unfold MX50.factor;positivity)]
    have l := f.full hi hx hX a hr
    have ht : (Nat.log 2 X:ℝ)+1 ≤ T H :=
      le_trans (add_le_add_left (Nat.cast_le.mpr (Nat.log_mono_right hX.le)) _) hu
    have hn : (nextCut H i d j v:ℝ)+1 ≤ T H :=
      le_trans (by gcongr; exact (cut_pair a l).2.2) ht
    have ha : ((tags (firstCut H i d) j v).card:ℝ) ≤ 2*T H := by
      have hh := Nat.cast_le (α:=ℝ) |>.mpr (tags_bound a l)
      push_cast at hh
      exact hh.trans (by gcongr)
    unfold specRow
    have hp := fpos H i d
    have ht' : 0 ≤ T H := by unfold T;positivity
    unfold Save at hs
    gcongr ?_ * (_ * (?_ * (_ * ?_)))
  · exact (he rfl).elim
end MX52A
