import Cycle77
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

variable {a b : ℕ}

theorem column (hq : 0 < q) (hx : X.Coprime q) (a l u : ℕ) (hd : 0<d) :
    |∑ n ∈ Ioc l u, if d ∣ n then residue X q (a*n) else 0| ≤ 2 := by
  rw [←sum_filter]
  have he : (∑ n ∈ Ico (l/d+1) (u/d+1), residue X q ((a*d)*n)) =
      ∑ n ∈ (Ioc l u).filter (fun n => d ∣ n), residue X q (a*n) := by
    apply sum_bij (fun n _ => n*d)
    · intro n hn
      obtain ⟨hl,hu⟩ := mem_Ico.mp hn
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,dvd_mul_left _ _⟩
      · exact lt_of_not_ge (fun h => by have := (Nat.le_div_iff_mul_le hd).mpr h;omega)
      exact (Nat.le_div_iff_mul_le hd).mp (by omega)
    · intro x _ y _ h
      exact Nat.eq_of_mul_eq_mul_right hd h
    · intro n hn
      obtain ⟨hn,h⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
      refine ⟨n/d,mem_Ico.mpr ⟨?_,?_⟩,Nat.div_mul_cancel h⟩
      · have hi : ¬n/d ≤ l/d := by
          rw [Nat.le_div_iff_mul_le hd,Nat.div_mul_cancel h]
          omega
        omega
      have : n / d ≤ u / d := Nat.div_le_div_right hu
      omega
    · intro x _
      congr 1
      ring
  rw [←he]
  exact stretch hq hx .. 

def polynomial (c : ℕ → ℝ) (D n : ℕ) :=
  ∑ d ∈ Icc 1 D, if d ∣ n then c d else 0

theorem free (hq : 0 < q) (hx : X.Coprime q) (a l u D : ℕ)
    (c : ℕ → ℝ) (hc : ∀ d, |c d| ≤ 1) :
    |∑ n ∈ Ioc l u, polynomial c D n * residue X q (a*n)| ≤ 2*D := by
  simp only [polynomial,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (b:=∑ _d ∈ Icc 1 D, (2:ℝ))
  · apply sum_le_sum
    intro d hd
    simp only [← mul_ite_zero,←mul_sum,abs_mul]
    exact (mul_le_mul (hc d) (column hq hx a l u (mem_Icc.mp hd).1)
      (abs_nonneg _) one_pos.le).trans (by norm_num)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  simp [mul_comm]
end MX77
