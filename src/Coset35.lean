import Full34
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
variable {U : CuspSpace32} {m n p q r d e k : ℕ} {h : Bool} {F G : Field31}

theorem conjugate35 (nz : p ≠ 0) {g : G33} (hg : g ∈ Gamma0 (n*p)) :
    ∃ b ∈ Gamma0 n, g 1 0 = (p:ℤ)*b 1 0 ∧ g 1 1 = b 1 1 ∧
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
  refine ⟨b,hb,?_,rfl,?_⟩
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

theorem liftCosets35 [Fact p.Prime] (sf : Squarefree (m*r*p)) (hd : d ∣ r)
    (nz : d ≠ 0) :
    ∃ σ : Equiv.Perm (Option (ZMod p)), ∀ i,
      ∃ g : G33, g * (gammaRep33 m p (σ i))⁻¹ ∈ Gamma0 (m*p) ∧
      ∀ z, hd33 g (zoom33 nz z) = hd33 (gammaRep33 (m*r) p i) z ∧
        zoom33 nz (gammaRep33 (m*r) p i • z) = g • zoom33 nz z := by
  have cp := Nat.coprime_of_squarefree_mul sf
  have cm := cp.of_dvd_left (dvd_mul_right m r)
  choose b hb c t z using fun i =>
    conjugate35 nz (sub33 (Nat.mul_dvd_mul_left m hd) (rep_mem33 (m*r) p i))
  choose j hj using fun i => choose33 cm (hb i)
  have inj : Function.Injective j := by
    intro i l e
    have a := hj i
    rw [e] at a
    have B := (Gamma0 (m*p)).mul_mem a ((Gamma0 (m*p)).inv_mem (hj l))
    rw [show b i * (gammaRep33 m p (j l))⁻¹ *
        (b l * (gammaRep33 m p (j l))⁻¹)⁻¹ = b i * (b l)⁻¹ by group] at B
    apply rep_sep33 cp
    refine (both33 cp).mpr ⟨(Gamma0 (m*r)).mul_mem (rep_mem33 _ _ i)
      ((Gamma0 (m*r)).inv_mem (rep_mem33 _ _ l)),?_⟩
    have w := gamma33.mp ((both33 cm).mp B).2
    rw [bottom33] at w
    rw [gamma33,bottom33,c i,c l,t i,t l]
    rw [mul_assoc,show b i 1 1 * ((d:ℤ) * b l 1 0) = (d:ℤ) * (b i 1 1 * b l 1 0) by ring,← mul_sub]
    exact dvd_mul_of_dvd_right w _
  exact ⟨Equiv.ofBijective j ((Fintype.bijective_iff_injective_and_card j).mpr ⟨inj,rfl⟩),
    fun i => ⟨b i,hj i,z i⟩⟩

end Spec

end Estimate
end MX19
