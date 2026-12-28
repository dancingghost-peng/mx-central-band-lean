import Action33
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

variable {n p k : ℕ} {h : Bool}
theorem traceauto33 [Fact p.Prime] {f : ℍ → ℂ} (sf : Squarefree (n*p))
    (u : Autom33 (n*p) h k f) :
    Autom33 n h k (fun z => ∑ i, Slash33 h k (gammaRep33 n p i) f z) := by
  have cp := Nat.coprime_of_squarefree_mul sf
  apply autoi33.mpr
  intro g hg
  choose j hj using fun i => choose33 cp ((Gamma0 n).mul_mem (rep_mem33 n p i) hg)
  have inj : Function.Injective j := by
    intro i l e
    have a := hj i
    rw [e] at a
    have b := (Gamma0 (n*p)).mul_mem a ((Gamma0 (n*p)).inv_mem (hj l))
    apply rep_sep33 cp
    have r : gammaRep33 n p i * g * (gammaRep33 n p (j l))⁻¹ *
        (gammaRep33 n p l * g * (gammaRep33 n p (j l))⁻¹)⁻¹ =
        gammaRep33 n p i * (gammaRep33 n p l)⁻¹ := by group
    rwa [r] at b
  let σ := Equiv.ofBijective j (Fintype.bijective_iff_injective_and_card j |>.mpr ⟨inj,rfl⟩)
  funext z
  change star (phase33 h k (hd33 g z)) * (∑ i, Slash33 h k (gammaRep33 n p i) f (g • z)) = _
  rw [mul_sum]
  refine Fintype.sum_equiv σ _ _ ?_
  intro i
  change Slash33 h k g (Slash33 h k (gammaRep33 n p i) f) z =
    Slash33 h k (gammaRep33 n p (j i)) f z
  have t := autoi33.mp u _ (hj i)
  rw [← slashprod33,show gammaRep33 n p i * g = gammaRep33 n p i * g *
    (gammaRep33 n p (j i))⁻¹ * gammaRep33 n p (j i) by group,
    slashprod33,t]

theorem upauto33 {F : Field31} (nz : p ≠ 0) (u : Autom33 n h k (pull33 F)) :
    Autom33 (n*p) h k (pull33 (dilate31 p F)) := by
  intro g hg z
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
  rw [zoomval33 nz,zoomval33 nz,e,u _ hb,t]

end Spec

end Estimate
end MX19
