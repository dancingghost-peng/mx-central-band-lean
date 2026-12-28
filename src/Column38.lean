import Action33
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup
open scoped Classical
variable {n d k : ℕ} {h : Bool} {f g : ℍ → ℂ}

/- Reduce the first column of diag(d,1) * g, with the sign fixed by gcd. -/
theorem primitive38 (x y : ℤ) (nz : x ≠ 0 ∨ y ≠ 0) :
    ∃ (m : ℕ) (A : G33), 0 < m ∧ x = (m:ℤ)*A 0 0 ∧ y = (m:ℤ)*A 1 0 := by
  let m := x.gcd y
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left x y
  obtain ⟨c,hc⟩ := Int.gcd_dvd_right x y
  have ne : (m:ℤ) ≠ 0 := by
    intro e
    change (x.gcd y:ℤ) = 0 at e
    rw [e,zero_mul] at ha hc
    exact nz.elim (· ha) (· hc)
  have t : a*x.gcdA y + c*x.gcdB y = 1 := by
    apply mul_left_cancel₀ ne
    rw [mul_one,mul_add,← mul_assoc,← mul_assoc,← ha,← hc]
    exact (Int.gcd_eq_gcd_ab x y).symm
  let A : G33 := ⟨!![a, -(x.gcdB y);c, x.gcdA y],by
    rw [Matrix.det_fin_two]
    change a*x.gcdA y - -(x.gcdB y)*c = 1
    linear_combination t⟩
  exact ⟨m,A,Nat.pos_of_ne_zero (by exact_mod_cast ne),ha,hc⟩

structure Tri38 (d : ℕ) (g : G33) where
  A : G33
  m : ℕ
  r : ℤ
  pos : 0 < m
  a : (d:ℤ)*g 0 0 = (m:ℤ)*A 0 0
  c : g 1 0 = (m:ℤ)*A 1 0
  b : (m:ℤ)*d*g 0 1 = (m:ℤ)*r*A 0 0 + d*A 0 1
  e : (m:ℤ)*g 1 1 = (m:ℤ)*r*A 1 0 + d*A 1 1

def decompose38 (hd : d ≠ 0) (g : G33) : Tri38 d g := by
  have e := g.property
  rw [Matrix.det_fin_two] at e
  have t : (d:ℤ)*g 0 0 ≠ 0 ∨ g 1 0 ≠ 0 := by
    by_contra! h
    have b := (mul_eq_zero.mp h.1).resolve_left (by exact_mod_cast hd)
    rw [b,h.2] at e
    norm_num at e
  let P := primitive38 _ _ t
  let m := P.choose
  let A := P.choose_spec.choose
  have s : 0 < m ∧ (d:ℤ)*g 0 0 = (m:ℤ)*A 0 0 ∧ g 1 0 = (m:ℤ)*A 1 0 :=
    P.choose_spec.choose_spec
  have u := A.property
  rw [Matrix.det_fin_two] at u
  have v : (m:ℤ)*(A 0 0*g 1 1 - A 1 0*d*g 0 1) = d := by
    linear_combination (d:ℤ)*e - g 1 1*s.2.1 + d*g 0 1*s.2.2
  refine ⟨A,m,A 1 1*d*g 0 1 - A 0 1*g 1 1,s.1,s.2.1,s.2.2,?_,?_⟩
  · linear_combination -(m:ℤ)*d*g 0 1*u + A 0 1*v
  · linear_combination -(m:ℤ)*g 1 1*u + A 1 1*v

end Spec
end Estimate
end MX19
