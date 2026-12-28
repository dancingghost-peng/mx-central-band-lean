import Group77
open Finset Filter
noncomputable section
namespace MX78
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
variable {H d X M N k j D p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX77 (m0 n0 J bigAt colsAt freeCost y0 d0 breadth admissible)
open MX48 (cut rough)
variable {A : Finset Four} {a b : Four}

variable {l u : Four → ℕ}
def Safe (A : Finset Four) (X : ℕ) (l u : Four → ℕ) :=
  ∀ b∈A, ∀ v ∈ Ioc (l b) (u b), b.prod*v ∈ Ico 1 X

def grid (A : Finset Four) (l u : Four → ℕ) (X q : ℕ) (f : ℕ → ℝ) :=
  ∑ b ∈ A, ∑ v ∈ Ioc (l b) (u b), f v * residue X q (b.prod * v)
def onGrid (l u : Four → ℕ) (n : ℕ) (b : Four) (f : ℕ → ℝ) :=
  if n / b.prod ∈ Ioc (l b) (u b) then f (n / b.prod) else 0
def along (A : Finset Four) (l u : Four → ℕ) (n : ℕ) (f : ℕ → ℝ) :=
  ∑ b ∈ colsAt A n, onGrid l u n b f
theorem change_grid (h : Safe A X l u) (q : ℕ) (f : ℕ → ℝ) :
    grid A l u X q f = ∑ n ∈ Ico 1 X, along A l u n f * residue X q n := by
  unfold grid along colsAt onGrid
  simp only [sum_mul,sum_filter,ite_mul,zero_mul]
  rw [sum_comm (s:=Ico 1 X)]
  apply sum_congr rfl
  intro b hb
  rw [←sum_filter,←sum_filter]
  apply sum_bij (fun v _ => b.prod*v)
  · intro v hv
    have h0 := h b hb v hv
    have hp : 0 < b.prod := Nat.pos_of_ne_zero (left_ne_zero_of_mul
      (by have := mem_Ico.mp h0;omega : b.prod*v ≠ 0))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h0,dvd_mul_right _ _⟩,by
      rw [Nat.mul_div_cancel_left _ hp];exact hv⟩
  · intro v hv w _ he
    have hi := mem_Ico.mp (h b hb v hv)
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero
      (left_ne_zero_of_mul (by omega : b.prod*v ≠ 0))) he
  · intro n hn
    exact ⟨n / b.prod,(mem_filter.mp hn).2,Nat.mul_div_cancel' (mem_filter.mp (mem_filter.mp hn).1).2⟩
  intro v hv
  have hi := mem_Ico.mp (h b hb v hv)
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul
    (by omega : b.prod*v ≠ 0)))]

theorem grid_plus (A : Finset Four) (l u : Four → ℕ) (X q : ℕ) (f g : ℕ → ℝ) :
    grid A l u X q (fun v => f v + g v) = grid A l u X q f + grid A l u X q g := by
  simp only [grid,add_mul,sum_add_distrib]
end MX78
