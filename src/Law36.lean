import Factor36
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open scoped Topology
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup
open scoped ComplexInnerProductSpace
open Module
variable {R : Ambient33} {m n p q r l k : ℕ} {h : Bool} {F G : Field31} {g b : G33} {f : ℍ → ℂ}

namespace Local36
open tensor36
variable {b : ℕ → ℝ} (A : Local36 q h b)

theorem law : hecke31 q A.value := by
  intro d m hd hm
  apply Complex.ofReal_injective
  have u := mul_ne_zero hd.ne' hm.ne'
  let B (i : Axis (d*m)) (r : ℕ) :=
    A.C i.val (d.factorization i.val-r+(m.factorization i.val-r))
  have t (i : Axis (d*m)) :
      A.C i.val (d.factorization i.val) * A.C i.val (m.factorization i.val) =
      ∑ r ∈ allowed q (d.gcd m) i.val, B i r := A.pair hd.ne' hm.ne' _ (tensor36.prime i)
  rw [Complex.ofReal_mul,Complex.ofReal_sum,A.widen u (dvd_mul_right d m),
    A.widen u (dvd_mul_left m d),← prod_mul_distrib,
    prod_congr rfl (fun i _ => t i),
    tensor q u ((Nat.gcd_dvd_left d m).trans (dvd_mul_right d m)) B]
  apply sum_congr rfl
  intro c hc
  obtain ⟨v,w⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp (mem_filter.mp hc).1).1
  have h₁ := Nat.div_pos (Nat.le_of_dvd hd v) (Nat.pos_of_dvd_of_pos v hd)
  have h₂ := Nat.div_pos (Nat.le_of_dvd hm w) (Nat.pos_of_dvd_of_pos w hm)
  rw [A.widen u (Nat.mul_dvd_mul (Nat.div_dvd_of_dvd v) (Nat.div_dvd_of_dvd w))]
  refine prod_congr rfl ?_
  intro i _
  rw [Nat.factorization_mul h₁.ne' h₂.ne',Nat.factorization_div v,Nat.factorization_div w]
  rfl

def euler : Euler31 q h A.value where
  x := A.x
  y := A.y
  bound := A.bound
  good p hp v := ⟨by rw [A.mul p hp,if_neg v],by rw [A.prime hp,A.sum p hp]⟩
  product n _ := A.cast n
end Local36

end Spec

end Estimate
end MX19
