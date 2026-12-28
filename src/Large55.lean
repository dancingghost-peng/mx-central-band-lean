import Conduct55
open Finset Filter
noncomputable section
namespace MX55
open MX MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

variable {q : ℕ} {e : Ax}

def highTile (H t X q : ℕ) (e : Ax) :=
  (∑ χ ∈ ((univ : Finset (Ch q)).erase 1).filter (fun χ => barrier H < χ.conductor),
    signal H t X e χ)/(q.totient:ℂ)

def upperSeven (H X t q : ℕ) :=
  (-(1:ℂ)/4) * ∑ e ∈ activeTags H, highTile H t X q e

theorem tag_bound (a : Room H) : ((activeTags H).card:ℝ) ≤ (logScale H)^8 := by
  have hh := a.big
  have hx : (2:ℝ) ≤ H := by exact_mod_cast hh
  have hc : 0 < log 2 := log_pos (by norm_num)
  have h := a.one
  have hk : (Nat.log 2 H:ℝ)+1 ≤ (1/log 2+1)*log H := by
    rw [←natFloor_logb_natCast]
    push_cast
    have hv := Nat.floor_le (show 0 ≤ logb 2 H from logb_nonneg (by norm_num) (by linarith))
    simp only [logb,div_eq_mul_inv] at hv ⊢
    linarith
  have hi : (Nat.log 2 H:ℝ)+1 ≤ (logScale H)^2 := hk.trans (by
    rw [sq];exact mul_le_mul a.base a.lo (by linarith) a.pos.le)
  apply (Nat.cast_le.mpr (tag_count H)).trans
  push_cast
  exact (pow_le_pow_left₀ (by positivity) hi 4).trans (by rw [←pow_mul])

theorem tile_diff (sw : PrimeSW H) (a : Room H) (ht : t ≤ H)
    (hq : 0 < q) (hu : q ≤ H) (hx : X.Coprime q) :
    ‖(tileSum H X t q e:ℂ) - highTile H t X q e‖ ≤ size H 196 / q.totient := by
  have he := sum_filter_add_sum_filter_not ((univ : Finset (Ch q)).erase 1)
    (fun χ => χ.conductor ≤ barrier H) (signal H t X e)
  simp only [not_le] at he
  rw [mode_split hq hx,←he,highTile,←sub_div,add_sub_cancel_right,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun χ h => small_signal (e:=e) (X:=X) sw a ht hq hu χ h).trans
  rw [sum_const,nsmul_eq_mul]
  have hl := a.pos
  apply (mul_le_mul_of_nonneg_right (small_number hq H)
    (by unfold size;positivity : 0 ≤ size H 396)).trans
  unfold size
  exact le_of_eq (by field_simp)

theorem one_modulus (sw : PrimeSW H) (a : Room H) (ht : t ≤ H/2)
    (hq : 0 < q) (hu : q ≤ H) (hx : X.Coprime q) :
    ‖(early (fixed H) X t 7 q:ℂ) - upperSeven H X t q‖ ≤
      size H 188/4 * (1/(q.totient:ℝ)) := by
  rw [early_seven ht,upperSeven,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_one,show ((↑(4:ℝ)):ℂ)=4 by norm_num,←mul_sub,
    ←sum_sub_distrib,norm_mul,show ‖-(1:ℂ)/4‖=1/4 by norm_num]
  have hl := a.pos
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun e _ => tile_diff (e:=e) sw a (by omega : t ≤ H) hq hu hx))
      (by norm_num : (0:ℝ) ≤ 1/4)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (tag_bound a)
    (by unfold size;positivity : 0 ≤ size H 196/q.totient)) (by norm_num : (0:ℝ) ≤ 1/4)).trans
  have hp : 0 < q.totient := Nat.totient_pos.mpr hq
  unfold size
  exact le_of_eq (by field_simp)

end MX55
