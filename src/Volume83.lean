import Lengths83
open Finset Filter
noncomputable section
namespace MX83
open MX Real MX79
open MX80 MX81 MX82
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

open MX48 (moduli bands band Qs Ax tile low oriented Perm cut rough)
open MX77 (m0 n0 breadth)
open MX55 (active55 sorted55 perm55)
variable {e : Ax} {a₀ y₀ : Four}

def size3 (e : Ax) (r : Bool) := m0 e * (kBase e r*jBase e)

theorem volume83 (hy : Setup H t B e a₀) (ht : t ≤ H/2) (r : Bool) :
    (H:ℝ)/logScale H^20 < 16 * (size3 e r:ℝ) ∧ size3 e r ≤ H := by
  obtain ⟨hm,hl,hu⟩ := mem_filter.mp hy.live
  obtain ⟨⟨ml,mh⟩,nl,nh⟩ := MX77.ranges hm
  have ha : n0 e ≤ kBase e r*jBase e := by
    have hh : kStart e ≤ kBase e r := by unfold kBase;split <;> omega
    exact Nat.mul_le_mul_right _ hh
  have hb : kBase e r*jBase e ≤ 2*n0 e := by
    have hh : kBase e r ≤ 2*kStart e := by unfold kBase;split <;> omega
    exact (Nat.mul_le_mul_right (jBase e) hh).trans_eq (by rw [mul_assoc];rfl)
  have hj : (H:ℝ)/logScale H^20 < a₀.prod := Nat.lt_of_floor_lt hl
  have hh : a₀.prod ≤ 16*size3 e r := by
    rw [MX77.prod_eq]
    apply (Nat.mul_le_mul mh.le nh.le).trans
    calc
      2*m0 e*(8*n0 e) = 16*(m0 e*n0 e) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha)
  refine ⟨hj.trans_le (by exact_mod_cast hh),?_⟩
  have hu' : size3 e r ≤ 2*a₀.prod := by
    apply (Nat.mul_le_mul ml hb).trans
    rw [MX77.prod_eq,mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ nl)
  omega

end MX83

