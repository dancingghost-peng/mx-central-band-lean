import Rate78
open Finset Filter
noncomputable section
namespace MX78
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
variable {H d X M N k j D p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX77 (m0 n0 J bigAt colsAt freeCost y0 d0 breadth admissible)
open MX48 (cut rough)
variable {A : Finset Four} {a b : Four}

def combine (H X t q : ℕ) (f : Ax → ℕ → ℕ → ℝ) :=
  (1:ℝ)/4 * ∑ e ∈ flying H t, ∑ i ∈ keys H X (K78 H), f (face H t e) i q

theorem combine_price (h : MX53.Room H) (X t : ℕ) (Q : Finset ℕ)
    (f : Ax → ℕ → ℕ → ℝ)
    (hf : ∀ e i, (∑ q ∈ Q, |f e i q|) ≤ H/logScale H^(147:ℝ)) :
    (∑ q ∈ Q, |combine H X t q f|) ≤ H/logScale H^(3:ℝ) := by
  have hp := h.pos
  have he : ((flying H t).card:ℝ) ≤ logScale H^(8:ℝ) := by
    rw [show (8:ℝ)=(↑(8:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact (Nat.cast_le.mpr (card_le_card (fly_sub H t))).trans (MX55.tag_bound h)
  apply le_trans (b:=∑ q ∈ Q, ∑ e ∈ flying H t, ∑ i ∈ keys H X (K78 H), |f (face H t e) i q|)
  · apply sum_le_sum
    intro q _
    rw [combine,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : |(1:ℝ)/4|≤1)).trans
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun _ _ => abs_sum_le_sum_abs ..))
  rw [sum_comm]
  apply le_trans (b:=∑ _e ∈ flying H t, ∑ _i ∈ keys H X (K78 H), H/logScale H^(147:ℝ))
  · apply sum_le_sum
    intro e _
    rw [sum_comm]
    exact sum_le_sum (fun i _ => hf (face H t e) i)
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
  apply (mul_le_mul he (mul_le_mul_of_nonneg_right (grid_size h X).2 (by positivity))
    (by positivity) (by positivity)).trans
  rw [←mul_assoc,←Real.rpow_add hp,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_right_comm,←Real.rpow_add hp,show (8:ℝ)+136+3=147 by norm_num,mul_comm]
    
theorem three (h : MX53.Room H) :
    (H:ℝ)/logScale H^(3:ℝ) + H/logScale H^(3:ℝ) + H/logScale H^(3:ℝ) ≤
      H/logScale H^(9/4:ℝ) := by
  have hp := h.pos
  have hr : 3 ≤ logScale H^(3/4:ℝ) := by
    have hi := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 16)
      (by linarith [h.large] : 16 ≤ logScale H) (by norm_num : (0:ℝ) ≤ 3/4)
    apply le_trans _ hi
    rw [show (16:ℝ)=2^(4:ℕ) by norm_num,←Real.rpow_natCast,
      ←Real.rpow_mul (by norm_num)]
    norm_num
  rw [show (3:ℝ) = 9/4+3/4 by norm_num, Real.rpow_add hp,←div_div,←add_div,←add_div,
    div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (H:ℝ)/logScale H^(9/4:ℝ))]
end MX78
