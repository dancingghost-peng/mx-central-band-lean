import Square82
import End81
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

def single (X q d : ℕ) (W : Trip → ℂ) (x : Trip) :=
  W x * (𝐞 (angle X q d x):ℂ)
def cross82 (X q d : ℕ) (W : Trip → ℂ) (z : Duo) :=
  (single X q d W z.1 * conj (single X q d W z.2)).re
def coeff82 (W : Trip → ℂ) (z : Duo) := W z.1 * conj (W z.2)
def eqPart (X N b q d : ℕ) (S : Finset ℕ) (U : ℝ) (W : Trip → ℂ) :=
  ∑ z ∈ zeros X N b q d S U, cross82 X q d W z
def diffPart (X N b q d : ℕ) (S : Finset ℕ) (U : ℝ) (W : Trip → ℂ) :=
  (keyTotal (commonD X N b (q.gcd d) S U) X q d (coeff82 W)).re

theorem off_key (hq : 0<q) (hd : 0<d) (X N b : ℕ) (S : Finset ℕ) (U : ℝ)
    (W : Trip → ℂ) :
    (∑ z ∈ other X N b q d S U, cross82 X q d W z) = diffPart X N b q d S U W := by
  have he (z : Duo) (hz : z ∈ other X N b q d S U) :
      cross82 X q d W z = (coeff82 W z * spin X q d z.1 z.2).re := by
    have hp := of_pair (mem_filter.mp hz).1
    have ht : (𝐞 (angle X q d z.1-angle X q d z.2):ℂ) = spin X q d z.1 z.2 :=
      paired hq hd hp.l.rb hp.r.rb z.1.2.2 z.2.2.2
    simp only [cross82,single,coeff82,map_mul]
    rw [mul_mul_mul_comm,MX81.difference,ht]
  rw [sum_congr rfl he,common_support hq hd,sum_filter,diffPart,keyTotal,←regroup,
    Complex.re_sum,commonD]
  apply sum_congr rfl
  intro z _
  rw [recover_spin]
  split
  · rfl
  · rw [mul_zero,Complex.zero_re]

theorem full_split (hq : 0<q) (hd : 0<d) (X N b : ℕ) (S : Finset ℕ) (U : ℝ)
    (W : Trip → ℂ) :
    ‖line82 X N b S U W (q,d)‖^2 = eqPart X N b q d S U W + diffPart X N b q d S U W := by
  have eq (z : ℂ) : ‖z‖^2 = (z*conj z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [←off_key hq hd,eqPart,zeros,other,sum_filter_add_sum_filter_not,eq,pairs,sum_product,
    line82,map_sum,sum_mul,Complex.re_sum]
  exact sum_congr rfl fun x _ => by rw [mul_sum,Complex.re_sum]; rfl

theorem norm_pair {W : Trip → ℂ} {z : Duo} (hw : Slim N U W)
    (hp : Pair X N b q d S U z) : ‖W z.1‖ * ‖W z.2‖ ≤ 1 :=
  mul_le_one₀ (hw _ hp.l.loR hp.l.bd) (norm_nonneg _) (hw _ hp.r.loR hp.r.bd)

end MX82

