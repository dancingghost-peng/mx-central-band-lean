import Domain36
import Product36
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

namespace AL36
theorem member (u : AL36 n q g) (a : Regular33 R)
    (v : F ∈ atLevel33 R n h k) :
    ∃ A ∈ atLevel33 R n h k, pull33 A = act36 u.nz g h k (pull33 F) := by
  let w := act36 u.nz g h k (pull33 F)
  refine ⟨planeFn33 w,?_,back33 _⟩
  change pull33 _ ∈ R h k ∧ Autom33 n h k (pull33 _)
  rw [back33]
  exact ⟨a.scale (a.translate v.1 g) u.nz,u.auto v.2⟩

theorem lower (u : AL36 (m*p) q g) (d : q ∣ m) : AL36 m q g :=
  ⟨u.nz,d,(Int.natCast_dvd_natCast.mpr (dvd_mul_right m p)).trans u.low,u.right⟩

theorem move (u : AL36 (m*p) q g) (d : q ∣ m) (hp : p ≠ 0) :
    ∃ c, AL36 m q c ∧ ∀ (h : Bool) (k : ℕ) (F : Field31) (z : ℍ),
      act36 u.nz g h k (pull33 (dilate31 p F)) z =
      act36 u.nz c h k (pull33 F) (zoom33 hp z) := by
  have e : q*p ∣ m*p := Nat.mul_dvd_mul d (dvd_refl p)
  have z := sub33 ((Nat.dvd_div_iff_mul_dvd u.dvd).mpr e) u.mem
  obtain ⟨c,_,ec,ed,_,t⟩ := scaleConj36 hp (n:=1) (g:=g) (by rwa [one_mul])
  refine ⟨c,⟨u.nz,d,?_,by rw [← ed];exact u.right⟩,?_⟩
  · obtain ⟨b,hb⟩ := u.low
    rw [Nat.cast_mul,ec] at hb
    refine ⟨b,mul_left_cancel₀ (show (p:ℤ) ≠ 0 from Nat.cast_ne_zero.mpr hp) ?_⟩
    linear_combination hb
  intro h k F w
  rw [act36,act36,Slash33,Slash33,zoomval33 hp,(t _).2,← (t _).1,
    zoomComm36 hp u.nz]

theorem atPrime (u : AL36 (m*p) p g) (v : F ∈ atLevel33 R m h k) (b : Bool) :
    pull33 (dilate31 (next33 (!b) p) F) =
    act36 u.nz g h k (pull33 (dilate31 (next33 b p) F)) := by
  cases b
  · change pull33 (dilate31 p F) = act36 _ _ _ _ (pull33 (dilate31 1 F))
    rw [dilone33]
    funext z
    rw [act36,autoi33.mp v.2 g (u.factor rfl),zoomval33 u.nz]
  obtain ⟨c,hc,_,t⟩ := u.companion
  rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero u.nz)] at hc
  change pull33 (dilate31 1 F) = act36 _ _ _ _ (pull33 (dilate31 p F))
  rw [dilone33]
  funext z
  change pull33 F z = star (phase33 h k (hd33 g (zoom33 u.nz z))) *
    pull33 (dilate31 p F) (map36 u.nz g z)
  rw [zoomval33 u.nz,(t z).1,(t z).2,phase_mul33 u.nz]
  exact (congrFun (autoi33.mp v.2 c hc) z).symm

theorem old (u : AL36 (m*p) q g) (a : Regular33 R) (hq : q.Prime) (hp : p.Prime)
    (v : F ∈ atLevel33 R m h k) (b : Bool) :
    ∃ j A, A ∈ atLevel33 R m h k ∧ pull33 (dilate31 (next33 j p) A) =
        act36 u.nz g h k (pull33 (dilate31 (next33 b p) F)) := by
  by_cases e : q=p
  · subst q;exact ⟨!b,F,v,u.atPrime v b⟩
  have d := (hq.dvd_mul.mp u.dvd).resolve_right (fun t => e ((Nat.prime_dvd_prime_iff_eq hq hp).mp t))
  cases b
  · obtain ⟨A,hA,t⟩ := (u.lower d).member a v
    exact ⟨false,A,hA,by simpa only [next33,Bool.false_eq_true,if_false,dilone33] using t⟩
  obtain ⟨c,w,z⟩ := u.move d hp.ne_zero
  obtain ⟨A,hA,t⟩ := w.member a v
  refine ⟨true,A,hA,?_⟩
  change pull33 (dilate31 p A) = act36 _ _ _ _ (pull33 (dilate31 p F))
  funext x
  rw [z h k F x,zoomval33 hp.ne_zero,t]

theorem fresh (u : AL36 n q g) (a : Regular33 R) (sf : Squarefree n) (hq : q.Prime)
    (v : New33 (atLevel33 R) n h k F) :
    ∃ A, New33 (atLevel33 R) n h k A ∧ pull33 A = act36 u.nz g h k (pull33 F) := by
  obtain ⟨A,hA,t⟩ := u.member a v.1
  refine ⟨A,⟨hA,?_⟩,t⟩
  intro m p hn hp b G w
  subst n
  obtain ⟨j,H,hH,e⟩ := u.old a hq hp w b
  have r : pull33 F = act36 u.nz g h k (pull33 A) := by rw [t,u.twice v.1.2]
  rw [actPet36 u a sf ((cusp33 a).up sf hp w b) hA e r]
  exact v.2 _ _ rfl hp j H hH
end AL36

end Spec

end Estimate
end MX19
