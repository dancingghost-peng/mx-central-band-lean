import Normal36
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

theorem actComp36 (uq : q ≠ 0) (ur : r ≠ 0) {c : G33}
    (e : ∀ z, hd33 c (zoom33 uq z) = hd33 b z ∧ zoom33 uq (b • z) = c • zoom33 uq z) :
    act36 ur b h k (act36 uq g h k f) =
      act36 (mul_ne_zero uq ur) (g*c) h k f := by
  funext z
  have a : zoom33 (mul_ne_zero uq ur) z = zoom33 uq (zoom33 ur z) := by
    apply UpperHalfPlane.ext
    change ((q*r:ℕ):ℂ)*z = (q:ℂ)*(r*z)
    rw [Nat.cast_mul,mul_assoc]
  change star (phase33 h k (hd33 b (zoom33 ur z))) *
    Slash33 h k g f (zoom33 uq (b • zoom33 ur z)) = Slash33 h k (g*c) f (zoom33 (mul_ne_zero uq ur) z)
  rw [a,slashprod33,(e _).2]
  simp only [Slash33,(e (zoom33 ur z)).1]

namespace AL36
theorem prod (u : AL36 n q g) (v : AL36 n r b) (d : q*r ∣ n)
    (h : Bool) (k : ℕ) (f : ℍ → ℂ) :
    ∃ c, AL36 n (q*r) c ∧
    act36 v.nz b h k (act36 u.nz g h k f) = act36 (mul_ne_zero u.nz v.nz) c h k f := by
  have vb : b ∈ Gamma0 q := sub33 ((Nat.dvd_div_iff_mul_dvd v.dvd).mpr
    (by rw [mul_comm];exact d)) v.mem
  obtain ⟨c,_,c₁,c₂,c₃,t⟩ := scaleConj36 u.nz (n:=1) (g:=b) (by rwa [one_mul])
  refine ⟨g*c,⟨mul_ne_zero u.nz v.nz,d,?_,?_⟩,actComp36 u.nz v.nz t⟩
  · rw [mulEntry36,Nat.cast_mul,show (q:ℤ)*r*(g 1 0*c 0 0 + g 1 1*c 1 0) =
      (q:ℤ)*g 1 0*(r*c 0 0) + (r:ℤ)*((q:ℤ)*c 1 0)*g 1 1 by ring,← c₁]
    exact dvd_add (dvd_mul_of_dvd_left u.low _) (dvd_mul_of_dvd_left v.low _)
  have gr := gamma33.mp (sub33 ((Nat.dvd_div_iff_mul_dvd u.dvd).mpr d) u.mem)
  rw [Nat.cast_mul,mulEntry36,c₃,← c₂]
  refine dvd_add ?_ (mul_dvd_mul u.right v.right)
  rw [mul_comm (g 1 0),mul_assoc]
  exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right gr _)

theorem comm (u : AL36 n q g) (v : AL36 n r b) (d : q*r ∣ n) (a : Autom33 n h k f) :
    act36 v.nz b h k (act36 u.nz g h k f) = act36 u.nz g h k (act36 v.nz b h k f) := by
  obtain ⟨c,hc,t⟩ := u.prod v d h k f
  obtain ⟨j,hj,s⟩ := v.prod u (by rw [mul_comm];exact d) h k f
  rw [t,s]
  have z : q*r ≠ 0 := hc.nz
  have w : AL36 n (q*r) j := by rw [mul_comm];exact hj
  have he (d l : ℕ) (x : d ≠ 0) (y : l ≠ 0) (eq : d=l) :
      act36 x j h k f = act36 y j h k f := by subst l;rfl
  exact (agree36 hc w a).trans (he _ _ z _ (mul_comm _ _))

theorem full (sf : Squarefree n) : AL36 n n ModularGroup.S := by
  exact ⟨sf.ne_zero,dvd_refl _,dvd_mul_right _ _,dvd_zero _⟩

theorem total (u : AL36 n q g) (sf : Squarefree n) (a : Autom33 n h k f) :
    act36 u.nz g h k (act36 sf.ne_zero ModularGroup.S h k f) =
    act36 sf.ne_zero ModularGroup.S h k (act36 u.nz g h k f) := by
  obtain ⟨r,e⟩ := u.dvd
  subst n
  obtain ⟨b,v⟩ := existsRep sf (dvd_mul_left r q)
  have w {x : ℍ → ℂ} (ax : Autom33 (q*r) h k x) :
      act36 sf.ne_zero ModularGroup.S h k x = act36 v.nz b h k (act36 u.nz g h k x) := by
    obtain ⟨c,hc,t⟩ := u.prod v (dvd_refl _) h k x
    rw [t]
    exact agree36 (full sf) hc ax
  rw [w a,w (u.auto a),u.comm v (dvd_refl _) (u.auto a)]
end AL36

end Spec

end Estimate
end MX19
