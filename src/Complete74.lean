import Cells74
import Weil74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

open MX19.Estimate.Spec
variable {f g : ℕ → ℂ} {l m : ℕ}

def phase (d : ℕ) (b : ℤ) (a : ℕ) := ec d (b * Nat.gcdA a d)

theorem phase_kl (d h k : ℕ) (b : ℤ) :
    (∑ a ∈ unitsK d, E d h a * E d k a * phase d b a) =
      signedKl (↑h+↑k) b d := by
  apply sum_congr rfl
  intro a _
  simp only [E,phase,ec,←Circle.coe_mul,←AddChar.map_add_eq_mul,←add_div,invK,
    Int.cast_mul,Int.cast_add,Int.cast_natCast]
  congr 2
  ring

theorem completion (hd : 0 < d) (f g : ℕ → ℂ) (N : ℕ) (b : ℤ) :
    (∑ u ∈ cells N d, (f u.1*g u.2)*phase d b (u.1%d)) =
      ∑ h ∈ range d, ∑ k ∈ range d, cf f N d h * cf g N d k *
          signedKl (↑h+↑k) b d := by
  rw [map_cells hd]
  simp_rw [invert hd,←phase_kl]
  simp_rw [sum_mul_sum]
  simp only [sum_mul,mul_sum]
  rw [sum_comm (s:=unitsK d) (t:=range d)]
  apply sum_congr rfl
  intro h _
  rw [sum_comm (s:=unitsK d) (t:=range d)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem complete_bound (W : Weil42) (hd : 0 < d) (hl : l.Coprime d) (hm : m.Coprime d)
    (hf : Cyclic l f) (hg : Cyclic m g) (N : ℕ) (b : ℤ) :
    ‖∑ u ∈ cells N d, (f u.1*g u.2)*phase d b (u.1%d)‖ ≤
      bill N d l * bill N d m * cost d b := by
  rw [completion hd]
  have hb : 0 ≤ cost d b := by unfold cost;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul (cost_cf hf hd hl N) (cost_cf hg hd hm N)
      (sum_nonneg fun _ _ => norm_nonneg _) (bill_nn hd _ _)) hb)
  rw [sum_mul_sum,sum_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro h _
  rw [sum_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro k _
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (tight W hd _ _) (by positivity)

end MX74
