import Raw35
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

theorem mulEntry36 (g b : G33) (i j : Fin 2) :
    (g*b : G33) i j = g i 0*b 0 j + g i 1*b 1 j := by
  change (g.val*b.val) i j = _
  rw [Matrix.mul_apply,Fin.sum_univ_two]

structure AL36 (n q : ℕ) (g : G33) : Prop where
  nz : q ≠ 0
  dvd : q ∣ n
  low : (n:ℤ) ∣ (q:ℤ)*g 1 0
  right : (q:ℤ) ∣ g 1 1

namespace AL36
theorem mem (u : AL36 n q g) : g ∈ Gamma0 (n/q) := by
  have t := u.low
  have e : (n:ℤ) = (q:ℤ)*(n/q:ℕ) := by exact_mod_cast (Nat.mul_div_cancel' u.dvd).symm
  rw [e] at t
  obtain ⟨a,ha⟩ := t
  rw [mul_assoc] at ha
  exact gamma33.mpr ⟨a,mul_left_cancel₀ (Nat.cast_ne_zero.mpr u.nz) ha⟩

theorem equiv (u : AL36 n q g) (v : AL36 n q b) : g * b⁻¹ ∈ Gamma0 n := by
  obtain ⟨s,hs⟩ := u.right
  obtain ⟨t,ht⟩ := v.right
  rw [gamma33,bottom33,hs,ht,show g 1 0 * ((q:ℤ)*t) - (q:ℤ)*s*b 1 0 =
    (q:ℤ)*g 1 0*t - (q:ℤ)*b 1 0*s by ring]
  exact dvd_sub (dvd_mul_of_dvd_left u.low _) (dvd_mul_of_dvd_left v.low _)

theorem factor (u : AL36 n q g) {m : ℕ} (e : n=m*q) : g ∈ Gamma0 m := by
  have v := u.mem
  rw [e,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero u.nz)] at v
  exact v

theorem existsRep (sf : Squarefree n) (d : q ∣ n) :
    ∃ g, AL36 n q g := by
  obtain ⟨m,rfl⟩ := d
  have cp := (Nat.coprime_of_squarefree_mul sf).isCoprime
  obtain ⟨a,b,e⟩ := cp
  let g : G33 := ⟨!![a,-b;(m:ℤ),(q:ℤ)],by
    rw [Matrix.det_fin_two];change a*(q:ℤ) - -b*m = 1;linear_combination e⟩
  exact ⟨g,left_ne_zero_of_mul sf.ne_zero,dvd_mul_right _ _,
    by rw [Nat.cast_mul];exact dvd_refl _,dvd_refl _⟩
end AL36

def act36 (hq : q ≠ 0) (g : G33) (h : Bool) (k : ℕ) (f : ℍ → ℂ) (z : ℍ) :=
  Slash33 h k g f (zoom33 hq z)

theorem agree36 (u : AL36 n q g) (v : AL36 n q b) (a : Autom33 n h k f) :
    act36 u.nz g h k f = act36 v.nz b h k f := by
  funext z
  have t := autoi33.mp a _ (u.equiv v)
  change Slash33 h k g f (zoom33 v.nz z) = Slash33 h k b f (zoom33 v.nz z)
  rw [show g = g*b⁻¹*b by group,slashprod33,t]

end Spec

end Estimate
end MX19
