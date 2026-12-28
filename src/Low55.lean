import Moment55
open Finset Filter
noncomputable section
namespace MX55
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

open ArithmeticFunction
theorem poly_abs (hn : 0 < n) (h : n ≤ H) : |poly H n| ≤ 1 := by
  by_cases e : n = 1
  · rw [e,poly_one,abs_zero]; norm_num
  have hp : 0 < Real.log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one,(show Real.log n * |poly H n| = |Real.log n * poly H n| by
    rw [abs_mul,abs_of_pos hp]),logarithm (by omega) h]
  change |if rough (MX48.cut H) n then vonMangoldt n else 0| ≤ _
  split
  · rw [abs_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_le_log
  rw [abs_zero]; exact hp.le

theorem low_row (s : Support H) (ht : t ≤ H/2) (q : ℕ) :
    |early s X t 3 q| ≤ ∑ n ∈ Icc 1 (Labels.lower H), |residue X q n| := by
  let S := (range t).filter (fun j => j+1 ≤ Labels.lower H)
  have e : early s X t 3 q = ∑ j ∈ S, poly H (j+1)*residue X q (j+1) := by
    unfold early S
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : j+1 ≤ Labels.lower H
    · simp [atN,MX48.line,MX48.large,hj,not_lt_of_ge hj]
    simp [atN,MX48.line,MX48.large,hj,lt_of_not_ge hj]
  have hu : S.image (·+1) ⊆ Icc 1 (Labels.lower H) := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨by omega,(mem_filter.mp hj).2⟩
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => abs_nonneg _))
  rw [sum_image (by intro j _ k _ he; exact Nat.add_right_cancel he :
    Set.InjOn (fun j : ℕ => j+1) S)]
  apply sum_le_sum
  intro j hj
  have := mem_range.mp (mem_filter.mp hj).1
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (poly_abs (by omega) (by omega))

theorem low_cost (a : Room H) (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2)
    (s : Support H) (hq : Q ⊆ Icc 1 H) : cost s X t Q 3 ≤ 160*size H 8 := by
  let S := Icc 1 (Labels.lower H)
  have hl := a.pos
  have hh := a.big
  have hu : (Labels.lower H:ℝ) ≤ size H 20 := Nat.floor_le (by positivity)
  have hp : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hlt : Labels.lower H < H := by
    exact_mod_cast hu.trans_lt (div_lt_self hp (one_lt_pow₀ (by linarith [a.large] :
      1 < logScale H) (by decide : 20 ≠ 0)))
  have hs : S ⊆ range X := fun n h => mem_range.mpr ((mem_Icc.mp h).2.trans_lt (hlt.trans_le hx))
  have hc : (S.card:ℝ) ≤ 32*size H (2*8+4) := by
    rw [show S.card = Labels.lower H by simp [S,Nat.card_Icc]]
    exact hu.trans (le_mul_of_one_le_left (by unfold size; positivity) (by norm_num))
  unfold cost
  apply (sum_le_sum fun q _ => low_row (X:=X) s ht q).trans
  rw [sum_comm]
  apply (sum_le_sum fun n hn => residue_sum Q (mem_range.mp (hs hn))).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply le_trans _ (short_bound a hx hX hq hc)
  apply add_le_add _ le_rfl
  apply Real.le_sqrt_of_sq_le
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun n => tau (X-n))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _))

end MX55
