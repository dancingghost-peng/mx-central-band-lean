import Div36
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
theorem scaleConj36 (nz : p ≠ 0) {g : G33} (hg : g ∈ Gamma0 (n*p)) :
    ∃ b ∈ Gamma0 n, g 1 0 = (p:ℤ)*b 1 0 ∧ g 1 1 = b 1 1 ∧ b 0 1 = (p:ℤ)*g 0 1 ∧
    ∀ z, hd33 b (zoom33 nz z) = hd33 g z ∧ zoom33 nz (g • z) = b • zoom33 nz z := by
  obtain ⟨c,hc⟩ := gamma33.mp hg
  rw [Nat.cast_mul] at hc
  let b : G33 := ⟨!![g 0 0,(p:ℤ)*g 0 1;(n:ℤ)*c,g 1 1],by
    have ht := g.property
    rw [Matrix.det_fin_two] at ht ⊢
    change g 0 0*g 1 1 - g 0 1*g 1 0 = 1 at ht
    rw [hc] at ht
    change g 0 0*g 1 1 - (p:ℤ)*g 0 1*((n:ℤ)*c) = 1
    linear_combination ht⟩
  have hb : b ∈ Gamma0 n := gamma33.mpr ⟨c,rfl⟩
  refine ⟨b,hb,?_,rfl,rfl,?_⟩
  · change g 1 0 = (p:ℤ)*((n:ℤ)*c)
    rw [hc];ring
  intro z
  have t : hd33 b (zoom33 nz z) = hd33 g z := by
    change (((n:ℤ)*c:ℤ):ℂ)*((p:ℂ)*z)+g 1 1 = (g 1 0:ℂ)*z+g 1 1
    rw [hc];push_cast;ring
  have e : zoom33 nz (g • z) = b • zoom33 nz z := by
    apply UpperHalfPlane.ext
    change (p:ℂ)*((g • z : ℍ):ℂ) = _
    rw [sl33,sl33,t,← mul_div_assoc]
    congr 1
    change _ = (g 0 0:ℂ)*((p:ℂ)*z)+(((p:ℤ)*g 0 1:ℤ):ℂ)
    push_cast;ring
  exact ⟨t,e⟩


theorem zoomComm36 (hq : q ≠ 0) (hr : r ≠ 0) (z : ℍ) :
    zoom33 hq (zoom33 hr z) = zoom33 hr (zoom33 hq z) := by
  apply UpperHalfPlane.ext
  change (q:ℂ)*(r*(z:ℂ)) = (r:ℂ)*(q*(z:ℂ))
  ring

def map36 (hq : q ≠ 0) (g : G33) (z : ℍ) := g • zoom33 hq z

namespace AL36
theorem normal (u : AL36 n q g) (hb : b ∈ Gamma0 n) :
    ∃ c ∈ Gamma0 n, (∀ z, map36 u.nz g (b • z) = c • map36 u.nz g z) ∧
      ∀ (h : Bool) (k : ℕ) (f : ℍ → ℂ) z,
      Slash33 h k b (act36 u.nz g h k f) z = act36 u.nz g h k (Slash33 h k c f) z := by
  have hn : n/q*q = n := Nat.div_mul_cancel u.dvd
  obtain ⟨d,hd,_,_,d01,e⟩ := scaleConj36 u.nz (n:=n/q) (g:=b) (by rwa [hn])
  have a : AL36 n q (g*d) := by
    refine ⟨u.nz,u.dvd,?_,?_⟩
    · have t := gamma33.mp ((Gamma0 (n/q)).mul_mem u.mem hd)
      have v := mul_dvd_mul (dvd_refl (q:ℤ)) t
      rwa [← Nat.cast_mul,Nat.mul_div_cancel' u.dvd] at v
    rw [mulEntry36,d01]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left u.right _)
  let c := g*d*g⁻¹
  have t : c*g = g*d := by unfold c;group
  refine ⟨c,a.equiv u,?_,?_⟩
  · intro z
    rw [map36,map36,(e z).2,← mul_smul,← mul_smul,t]
  intro h k f z
  change star (phase33 h k (hd33 b z)) * Slash33 h k g f (zoom33 u.nz (b • z)) =
    Slash33 h k g (Slash33 h k c f) (zoom33 u.nz z)
  rw [← slashprod33,t,slashprod33]
  simp only [Slash33, (e z).1,(e z).2]

theorem auto (u : AL36 n q g) (a : Autom33 n h k f) :
    Autom33 n h k (act36 u.nz g h k f) := by
  apply autoi33.mpr
  intro c hc
  obtain ⟨d,hd,_,t⟩ := u.normal hc
  funext z
  rw [t,autoi33.mp a _ hd]

theorem companion (u : AL36 n q g) :
    ∃ c ∈ Gamma0 (n/q), g*c ∈ Gamma0 n ∧ ∀ z,
      zoom33 u.nz (map36 u.nz g z) = c • z ∧
      hd33 g (zoom33 u.nz z) = (q:ℂ) * hd33 c z := by
  obtain ⟨d,e⟩ := u.right
  let c : G33 := ⟨!![(q:ℤ)*g 0 0,g 0 1;g 1 0,d],by
    have v := g.property
    rw [Matrix.det_fin_two] at v ⊢
    change g 0 0*g 1 1 - g 0 1*g 1 0 = 1 at v
    rw [e] at v
    change (q:ℤ)*g 0 0*d - g 0 1*g 1 0 = 1
    linear_combination v⟩
  refine ⟨c,gamma33.mpr (gamma33.mp u.mem),?_,?_⟩
  · rw [gamma33,mulEntry36,e]
    change (n:ℤ) ∣ g 1 0 * ((q:ℤ)*g 0 0) + (q:ℤ)*d*g 1 0
    rw [show g 1 0 * ((q:ℤ)*g 0 0) + (q:ℤ)*d*g 1 0 = (q:ℤ)*g 1 0*(g 0 0+d) by ring]
    exact dvd_mul_of_dvd_left u.low _
  intro z
  have t : hd33 g (zoom33 u.nz z) = (q:ℂ) * hd33 c z := by
    change (g 1 0:ℂ)*((q:ℂ)*z)+g 1 1 = (q:ℂ)*((g 1 0:ℂ)*z+d)
    rw [e];push_cast;ring
  refine ⟨?_,t⟩
  apply UpperHalfPlane.ext
  change (q:ℂ)*((g • zoom33 u.nz z : ℍ):ℂ) = _
  rw [sl33,sl33,t,← mul_div_assoc,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr u.nz)]
  congr 1
  change (g 0 0:ℂ)*((q:ℂ)*z)+g 0 1 = (((q:ℤ)*g 0 0:ℤ):ℂ)*z + g 0 1
  push_cast;ring

theorem twice (u : AL36 n q g) (a : Autom33 n h k f) :
    act36 u.nz g h k (act36 u.nz g h k f) = f := by
  obtain ⟨c,_,hc,t⟩ := u.companion
  funext z
  have e := congrFun (autoi33.mp a _ hc) z
  rw [slashprod33,Slash33] at e
  change star (phase33 h k (hd33 g (zoom33 u.nz z))) *
    Slash33 h k g f (zoom33 u.nz (map36 u.nz g z)) = f z
  rw [(t z).1,(t z).2,phase_mul33 u.nz]
  exact e
end AL36

end Spec

end Estimate
end MX19
