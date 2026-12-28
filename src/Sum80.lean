import Cells80
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

abbrev Kernel := ℕ → ℕ → ℕ → ℕ → ℝ
def grid (H X N b : ℕ) (Q : Finset ℕ) (c : ℕ → ℝ) (F : Kernel) :=
  ∑ q ∈ Q, ∑ d ∈ Q, if ((q.gcd d:ℕ):ℝ) ≤ gate H then
    c q*c d*MX79.restrict X N b q d (F q d) else 0

def prim (H X M : ℕ) : Kernel := fun q d p r => weight H M (pulse X q d p r)
theorem grid_orig (H X M N b : ℕ) (Q : Finset ℕ) (c : ℕ → ℝ) :
    grid H X N b Q c (prim H X M) = project H X M N b Q c := rfl

variable {F G' : Kernel}

def admits (H X N b : ℕ) (Q : Finset ℕ) (F G' : Kernel) (A : ℝ) : Prop :=
  ∀ q ∈ Q, ∀ d ∈ Q, (q.gcd d:ℝ) ≤ gate H →
  ∀ p ∈ usable X q N b, ∀ r ∈ usable X d N b, p ≠ r → |F q d p r - G' q d p r| ≤ A

theorem restrict_grid (w : Window H X M N (PrimeBand N b) Q) (ha : 0 ≤ A)
    (he : admits H X N b Q F G' A) (hq : q ∈ Q) (hd : d ∈ Q) (hg : (q.gcd d:ℝ) ≤ gate H) :
    |MX79.restrict X N b q d (F q d) - MX79.restrict X N b q d (G' q d)| ≤
      (2*(N:ℝ))^2*A := by
  rw [MX79.restrict,MX79.restrict,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _p ∈ usable X q N b, ∑ _r ∈ usable X d N b, A)
  · apply sum_le_sum
    intro p hp
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro r hr
    by_cases ht : p=r
    · rw [if_pos ht,if_pos ht,sub_self,abs_zero];exact ha
    rw [if_neg ht,if_neg ht]
    exact he q hq d hd hg p hp r hr ht
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,←mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (count_use w q) (count_use w d) (by positivity) (by positivity)) ha

theorem bound_grid (w : Window H X M N (PrimeBand N b) Q) (ha : 0 ≤ A)
    (he : admits H X N b Q F G' A) (hc : ∀ q ∈ Q, |c q| ≤ 1) :
    |grid H X N b Q c F - grid H X N b Q c G'| ≤
      (Q.card:ℝ)^2*((2*(N:ℝ))^2*A) := by
  rw [grid,grid,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _q ∈ Q, ∑ _d ∈ Q, (2*(N:ℝ))^2*A)
  · apply sum_le_sum
    intro q hq
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro d hd
    split
    next hg =>
      rw [←mul_sub,abs_mul,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (mul_le_one₀ (hc q hq) (abs_nonneg _) (hc d hd))).trans (restrict_grid w ha he hq hd hg)
    rw [sub_self,abs_zero];positivity
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,←mul_assoc,sq (Q.card:ℝ)]

end MX80

