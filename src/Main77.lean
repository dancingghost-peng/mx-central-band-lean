import Mass77
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

open MX53 (Room)
open MX72 (count okP C0 price err pop switched_count euler cost_price)
variable {V : Finset ℕ}
theorem real_table (a : MX53.Room H) (ht : t ≤ H/2) (hx : H ≤ X)
    (hp : okP H X P) (hv : ∀ v ∈ V, 0 < v) (Q : Finset ℕ) (k : ℕ) (B : ℝ) :
    (∑ e ∈ centralTags H B, MX72.count H X t e P Q V) ≤
      C0 H B * (∑ v ∈ V, max (price P k v) 0) +
      ∑ e ∈ centralTags H B, ∑ v ∈ V, err H X t e P k v := by
  have h := a.big
  apply (sum_le_sum (s:=centralTags H B) fun e _ =>
    switched_count (by omega : t < X) hp hv Q k e).trans
  simp only [sum_add_distrib]
  apply add_le_add_left
  apply le_trans _ (mul_le_mul_of_nonneg_right (central_mass a ht B)
    (sum_nonneg (fun v _ => le_max_right (price P k v) 0)))
  rw [sum_mul]
  apply sum_le_sum
  intro e _
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  have hcard : pop H X t v e ≤ (active55 H t e).card :=
    (card_filter_le ..).trans (card_filter_le ..)
  exact (mul_le_mul_of_nonneg_left (le_max_left _ (0:ℝ)) (Nat.cast_nonneg (pop H X t v e))).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (le_max_right ..))

theorem middle (a : MX53.Room H) (ht : t ≤ H/2) (hx : H ≤ X)
    (hp : okP H X P) (hv : ∀ v ∈ V, 0 < v) (Q : Finset ℕ) (k : ℕ) (B : ℝ) :
    (∑ e ∈ centralTags H B, MX72.count H X t e P Q V) ≤
      C0 H B * (∑ v ∈ V, (euler P v (-1) + euler P v 2 / 2^(2*k+1))) +
      ∑ e ∈ centralTags H B, ∑ v ∈ V, err H X t e P k v := by
  apply (real_table a ht hx hp hv Q k B).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => cost_price (fun p h => (hp p h).1) k v)
  have := MX53.bp
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold C0 MX65.bill
  positivity


end MX77
