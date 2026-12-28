import Return53
import Neighbors53
open Finset Filter
noncomputable section
namespace MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX50 MX52A

variable {q y R X : ℕ} {C : Finset Four} {Q : Finset ℕ}
theorem cost_nn (A : Finset ℕ) (M X q n : ℕ) : 0 ≤ MX53.unitCost A M X q n := by
  unfold MX53.unitCost
  exact add_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)

theorem one_unit (s : MX48.Scale) (h : Cover C Q) (hp : Smooth h s.test)
    (ht : ∀ a ∈ C.image inn, 0 < times a) (hb : ∀ a ∈ C.image inn, tau (times a) ≤ B)
    (X R : ℕ) (hq : q ∈ h.qs) (hy : y ∈ units q) :
    ‖∑ a ∈ hits C q y, ∑ b ∈ hits C q y,
        if near q R a b then high X q y s.test else 0‖ ≤
      ∑ a ∈ hits C q y, (B*(2*(R:ℝ)+1)) * MX53.unitCost h.ms s.n X q (times a) := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro a ha
  have hu : 0 < q := lt_trans Nat.zero_lt_one (hp.1 q hq)
  rw [←sum_filter,sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast]
  apply mul_le_mul (adj_count hu ht hb ha) _ (norm_nonneg _) (by unfold B;positivity)
  apply (back_le s h hp X hq hy).trans
  have he : times a ≡ y [MOD q] := (mem_filter.mp ha).2
  unfold MX53.unitCost
  simp_rw [show ∀ m, times a * m % q = y*m % q from fun m => he.mul_right m]
  exact le_rfl

theorem one_mod (s : MX48.Scale) (h : Cover C Q) (hp : Smooth h s.test)
    (ht : ∀ a ∈ C.image inn, 0 < times a) (hb : ∀ a ∈ C.image inn, tau (times a) ≤ B)
    (X R : ℕ) (hq : q ∈ h.qs) :
    ‖∑ y ∈ units q, ∑ a ∈ hits C q y, ∑ b ∈ hits C q y,
        if near q R a b then high X q y s.test else 0‖ ≤
      (B*(2*(R:ℝ)+1)) * (B * ∑ n ∈ (C.image inn).image times, MX53.unitCost h.ms s.n X q n) := by
  let w := MX53.unitCost h.ms s.n X q
  let c := B*(2*(R:ℝ)+1)
  have hc : 0 ≤ c := by unfold c B;positivity
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun y hy => one_unit s h hp ht hb X R hq hy)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (spread _ w ht hb (fun _ => cost_nn ..)) hc)
  rw [mul_sum,←sum_fiberwise_of_maps_to (s:=C.image inn) (t:=range q) (g:=fun a => times a%q)
    (fun a _ => mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_one.trans (hp.1 q hq))))]
  apply le_trans (b:=∑ y ∈ units q, ∑ a ∈ (C.image inn).filter (fun a => times a % q = y),
    c*w (times a))
  · apply sum_le_sum
    intro y hy
    rw [hits,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
    sum_nonneg (fun _ _ => mul_nonneg hc (cost_nn ..)))
end MX53
