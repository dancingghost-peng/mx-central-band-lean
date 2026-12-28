import Paint80
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

theorem masked_row (X N b q d : ℕ) (F : Kernel) :
    (∑ S ∈ (PrimeBand N b).powerset, 4*MX79.restrict X N b q d (mask S F q d)) =
      ((PrimeBand N b).powerset.card:ℝ)*MX79.restrict X N b q d (F q d) := by
  simp only [MX79.restrict,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  by_cases h : p=r
  · simp [h]
  simp only [if_neg h]
  exact mask_sum (mem_filter.mp hp).1 (mem_filter.mp hr).1 h F q d

theorem masked_grid (H X N b : ℕ) (Q : Finset ℕ) (c : ℕ → ℝ) (F : Kernel) :
    (∑ S ∈ (PrimeBand N b).powerset, 4*grid H X N b Q c (mask S F)) =
      ((PrimeBand N b).powerset.card:ℝ)*grid H X N b Q c F := by
  simp only [grid,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  by_cases h : (q.gcd d:ℝ) ≤ gate H
  · simp only [if_pos h,←mul_assoc]
    simp only [show (4:ℝ) * c q * c d = c q * c d * 4 by ring,mul_assoc]
    rw [←mul_sum,←mul_sum,masked_row]
    ring
  simp [h]

theorem choose_mask {F : Kernel} (ha : A < grid H X N b Q c F) :
    ∃ S ∈ (PrimeBand N b).powerset, A < 4 * grid H X N b Q c (mask S F) := by
  have ht : 0 < ((PrimeBand N b).powerset.card:ℝ) := by rw [card_powerset];positivity
  have hh := mul_lt_mul_of_pos_left ha ht
  rw [←masked_grid] at hh
  by_contra! hu
  have he := sum_le_sum hu
  rw [sum_const,nsmul_eq_mul] at he
  exact (not_lt_of_ge he) hh

end MX80

