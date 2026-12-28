import KernelSum82
import Data82
import Settle82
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

def five (X : ℕ) (z : Block) (K : Finset Key) (b : Key → ℂ) : ℂ :=
  ∑ a ∈ K, b a * inner82 X z a
variable {z : Block}
theorem bill_flat (H : ℕ) (B : ℝ) (z : Block) (F : Site → ℝ) :
    bill H B z F =
      ∑ i ∈ flat H B z.1, bump (i.1/z.2.1)*bump (i.2/z.2.2)*F i := by
  simp only [bill,flat,window,sum_filter,ite_mul,zero_mul]

theorem shift_cell (X N b : ℕ) (S : Finset ℕ) (U : ℝ) (W : Trip → ℂ)
    (hg : 0<g) (i : Site) (hi : i.1.Coprime i.2) :
    offF X N b S U W (up g i) =
    (∑ a ∈ labels82 X N b g S U, weights X N b g S U W a * twist X i a).re := by
  simp only [offF,diffPart,keyTotal,gcd_up hi,spin_up hg hi,labels82,weights]

theorem ready (h : Stage H B) (hm : margin H B) (hz : z ∈ inputs H B)
    (X N b : ℕ) (S : Finset ℕ) (U : ℝ) (W : Trip → ℂ) :
    bill H B z (offF X N b S U W) =
    (five X z (labels82 X N b z.1 S U) (weights X N b z.1 S U W)).re := by
  have hg := (input_spec h hm hz).1
  rw [bill_flat,reindex hg,five,←pack h hm hz]
  apply sum_congr rfl
  intro i hi
  have hu := (mem_filter.mp hi).2.2
  rw [shift_cell X N b S U W hg i hu]
  simp only [up,smooth,scale_cast]

end MX82

