import Arch82
import Expand81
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

def line82 (X N b : ℕ) (S : Finset ℕ) (U : ℝ) (W : Trip → ℂ) (i : ℕ × ℕ) :=
  ∑ x ∈ support X N b i.1 i.2 S U, W x * (𝐞 (angle X i.1 i.2 x):ℂ)
def whole (H X N b : ℕ) (B : ℝ) (S : Finset ℕ) (U : ℝ) (W : Trip → ℂ) :=
  ∑ i ∈ panel H B, ‖line82 X N b S U W i‖^2
theorem raw_to_panel (T : MX18.Test) (H X N b : ℕ) (B : ℝ) (S : Finset ℕ) (U : ℝ) :
    fullSecond T H X N b (box H B) S U =
      ∑ i ∈ panel H B, ‖fullCell T X N b i.1 i.2 S U‖^2 := by
  rw [fullSecond,panel,sum_filter]
  rfl
theorem vector_eq (T : MX18.Test) (X N b : ℕ) (S : Finset ℕ) (U : ℝ)
    (i : ℕ × ℕ) (a c D : ℝ) :
    line82 X N b S U (vector T X a c D) i =
    (path T X N b S U i c - path T X N b S U i a) / (((c-a)*D:ℝ):ℂ) := by
  rw [line82,path,path,←sum_sub_distrib,Finset.sum_div]
  exact sum_congr rfl fun x _ => by rw [vector,jump,←sub_mul,div_mul_eq_mul_div]
theorem whole_identity (T : MX18.Test) (H X N b : ℕ) (B : ℝ) (S : Finset ℕ) (U : ℝ)
    (a c D : ℝ) (ha : a<c) (hd : 0<D) :
    (∑ i ∈ panel H B, ‖path T X N b S U i c - path T X N b S U i a‖^2) =
    ((c-a)*D)^2*whole H X N b B S U (vector T X a c D) := by
  rw [whole,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hp := mul_pos (sub_pos.mpr ha) hd
  rw [vector_eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_pow,
    mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne')]

end MX82

