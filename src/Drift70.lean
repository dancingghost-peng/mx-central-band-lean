import Diag70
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

variable {i : Shape} {F : Finset UVJ}

theorem mean_le (F : Finset UVJ) (q r : ℕ) :
    ‖(MX69.B0 F q:ℂ)/(r.totient:ℂ)‖ ≤ (F.card:ℝ) := by
  have h : ‖(MX69.B0 F q:ℂ)‖ ≤ (F.card:ℝ) := by
    rw [MX69.B0,Complex.ofReal_sum]
    apply (norm_sum_le _ _).trans
    apply le_trans (b:= ∑ _t ∈ F, (1:ℝ))
    · refine sum_le_sum fun t _ => ?_
      split <;> simp
    simp
  rw [norm_div,Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos r.totient with he|he
  · simp [he]
  exact (div_le_self (norm_nonneg _) (by exact_mod_cast he : 1 ≤ (r.totient:ℝ))).trans h

theorem drift {g g' : ℕ → ℂ} {K : ℝ} (hp : 0 ≤ K)
    (diff : ∀ y, ‖g y - g' y‖ ≤ K) (F : Finset UVJ) (c q : ℕ) :
    ‖middle F c q g - middle F c q g'‖ ≤
    2*F.card*(F.card*K) + (F.card:ℝ)*F.card*(q*K) := by
  have hl : ‖MX69.lin F q g - MX69.lin F q g'‖ ≤ F.card*K := by
    apply fifo F
    intro t _
    split_ifs
    · exact diff _
    simpa using hp
  have hu : ‖MX69.unitTrace q g - MX69.unitTrace q g'‖ ≤ q*K := by
    apply (fifo (MX19.units q) (fun y _ => diff y)).trans
    have hh : (MX19.units q).card ≤ q :=
      (card_filter_le ..).trans (by simp)
    gcongr
  unfold middle
  rw [add_sub_add_comm,←mul_sub,←mul_sub]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_neg,show ‖(2:ℂ)‖=2 by norm_num]
  exact add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left (mean_le F q (c*q)) (by norm_num))
      hl (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul (mean_le F q (c*q)) (mean_le F q q)
      (norm_nonneg _) (by positivity)) hu (norm_nonneg _) (by positivity))

theorem row_drift (f : Frame H i d) (p : MX52A.Prep H MX52.order) (hc : F.card ≤ H)
    (c : ℕ) (hq : q ∈ MX69.modSet X d) :
    ‖((Qs d).val q:ℂ)*middle F c q (MX69.testHigh i X q) -
      ((Qs d).val q:ℂ)*middle F c q
        (fun y => MX19.partialHigh X q y i.m.test (MX49.frequencies (freq H i d)))‖ ≤
      7*(H:ℝ)^3*MX52A.firstLoss H := by
  rw [←mul_sub,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (MX50.shape_le ..)).trans
  have hp : 0 ≤ MX52A.firstLoss H := by unfold MX52A.firstLoss; positivity
  apply (drift hp (lowTail f p hq) F c q).trans
  have hq' : (q:ℝ) ≤ 5*H := by
    exact_mod_cast ((mem_Icc.mp (mem_filter.mp hq).1).2.trans (Nat.mul_le_mul_left 5 (qtop f)))
  apply le_trans (b:=2*(H:ℝ)*(H*MX52A.firstLoss H)+H*(H:ℝ)*(5*H*MX52A.firstLoss H))
  · gcongr
  have hb := mul_le_mul_of_nonneg_left f.h.le (by positivity :
    0 ≤ 2*(H:ℝ)^2*MX52A.firstLoss H)
  linarith
end MX70
