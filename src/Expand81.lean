import Real81
import Box81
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

def pairs (X N b q d : ℕ) (S : Finset ℕ) (U : ℝ) :=
  support X N b q d S U ×ˢ support X N b q d S U
def zeros (X N b q d : ℕ) (S : Finset ℕ) (U : ℝ) :=
  (pairs X N b q d S U).filter (fun z => delta81 q d z.1 z.2 = 0)
def other (X N b q d : ℕ) (S : Finset ℕ) (U : ℝ) :=
  (pairs X N b q d S U).filter (fun z => delta81 q d z.1 z.2 ≠ 0)

def interaction (T : MX18.Test) (X q d : ℕ) (z : Trip × Trip) :=
  (coeff T X q d z.1 * conj (coeff T X q d z.2)).re
def diag (T : MX18.Test) (X N b q d : ℕ) (S : Finset ℕ) (U : ℝ) :=
  ∑ z ∈ zeros X N b q d S U, interaction T X q d z

theorem split_cell (T : MX18.Test) (X N b q d : ℕ) (S : Finset ℕ) (U : ℝ) :
    ‖fullCell T X N b q d S U‖^2 = diag T X N b q d S U +
      ∑ z ∈ other X N b q d S U, interaction T X q d z := by
  have eq (z : ℂ) : ‖z‖^2 = (z*conj z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [diag,zeros,other,sum_filter_add_sum_filter_not,eq,pairs,sum_product,fullCell,map_sum,
    sum_mul,Complex.re_sum]
  exact sum_congr rfl fun x _ => by rw [mul_sum,Complex.re_sum];rfl

theorem second_box (h : Stage H B) 
    (hs : Q ⊆ MX48.moduli H X B) (hm : 0<M) (k : ℕ) (S : Finset ℕ) :
    second H X N b Q (mask S (fixedSide H X M N B k hm)) ≤
      fullSecond (MX79.test H M hm) H X N b (box H B) S (spanHz H N B k) := by
  exact (rect (MX79.test H M hm) H X N b Q S (spanHz H N B k)).trans
    (extend_pos _ _ _ _ _ _ _ (hs.trans (enlarge h X)))

end MX81

