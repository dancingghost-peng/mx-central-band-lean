import Set81
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

variable {ι : Type} {I : Finset ι}

theorem advance (F G : ι → ℂ) (ha : 0≤A) (hb : 0≤B) (hu : 0≤U)
    (hf : (∑ i ∈ I, ‖F i‖^2) ≤ U*A^2) (hg : (∑ i ∈ I, ‖G i‖^2) ≤ U*B^2) :
    (∑ i ∈ I, ‖F i + G i‖^2) ≤ U*(A+B)^2 := by
  have hc := sum_mul_sq_le_sq_mul_sq I (fun i => ‖F i‖) (fun i => ‖G i‖)
  have hh := hc.trans (mul_le_mul hf hg (by positivity) (by positivity))
  have he : (∑ i ∈ I, ‖F i‖*‖G i‖) ≤ U*A*B := by
    by_contra! h
    have hx := pow_lt_pow_left₀ h (by positivity) (show 2 ≠ 0 by decide)
    exact hx.not_ge (hh.trans_eq (by ring))
  calc
    _ ≤ ∑ i ∈ I, (‖F i‖^2 + ‖G i‖^2 + 2*(‖F i‖*‖G i‖)) := by
      apply sum_le_sum
      intro i _
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F i) (G i)) 2).trans
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,←mul_sum]
      exact (add_le_add (add_le_add hf hg) (mul_le_mul_of_nonneg_left he (by norm_num))).trans_eq (by ring)


end MX81

