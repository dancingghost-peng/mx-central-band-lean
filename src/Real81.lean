import Set81
import Common81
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

def side (T : MX18.Test) (X : ℕ) (U : ℝ) : Kernel := fun q d p r =>
  mark q d p r * (∑ i ∈ liveHz U, waves T X q d p r i).re

theorem re_cell (T : MX18.Test) (X N b q d : ℕ) (S : Finset ℕ) (U : ℝ) :
    MX79.restrict X N b q d (mask S (side T X U) q d) =
      (fullCell T X N b q d S U).re := by
  rw [MX79.restrict,fullCell,support,sum_filter,sum_product,Complex.re_sum]
  apply sum_congr rfl
  intro p _
  rw [sum_product,Complex.re_sum]
  apply sum_congr rfl
  intro r _
  by_cases h : p∈S ∧ r∉S
  · have hn : p ≠ r := fun e => h.2 (e ▸ h.1)
    by_cases hc : (r:ZMod (q.gcd d)) = p
    · simp [mask,side,coeff,mark,h.1,h.2,hc,hn]
    simp [mask,side,coeff,mark,h.1,h.2,hc,hn]
  simp [mask,h]

def squareCell (T : MX18.Test) (H X N b q d : ℕ) (S : Finset ℕ) (U : ℝ) :=
  if (q.gcd d:ℝ) ≤ gate H then ‖fullCell T X N b q d S U‖^2 else (0:ℝ)
def fullSecond (T : MX18.Test) (H X N b : ℕ) (Q S : Finset ℕ) (U : ℝ) :=
  ∑ x ∈ Q ×ˢ Q, squareCell T H X N b x.1 x.2 S U

theorem rect (T : MX18.Test) (H X N b : ℕ) (Q S : Finset ℕ) (U : ℝ) :
    second H X N b Q (mask S (side T X U)) ≤ fullSecond T H X N b Q S U := by
  apply sum_le_sum
  rintro ⟨q,d⟩ _
  simp only [MX80.tile,squareCell,re_cell]
  split
  · rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  simp

theorem extend_pos (T : MX18.Test) (H X N b : ℕ) (S : Finset ℕ) (U : ℝ) (hs : Q ⊆ P) :
    fullSecond T H X N b Q S U ≤ fullSecond T H X N b P S U := by
  apply sum_le_sum_of_subset_of_nonneg (product_subset_product hs hs)
  intro x _ _
  unfold squareCell;split <;> positivity

end MX81

