import Resolution34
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

variable {R : Ambient33} {n p : ℕ} {h : Bool}
namespace Resolution34
variable (D : Resolution34 (atLevel33 R))

theorem fitmem (n : ℕ) (h : Bool) (i k : ℕ) (w : (D.block n h i).fits k)
    (x : Vec34 (D.block n h i).d) :
    (D.block n h i).φ x ∈ atLevel33 R n h k := by
  have t := (D.block n h i).mem x
  cases h
  · rw [D.maass n _ k] at t;exact t
  · rw [w rfl] at t;exact t

theorem residual (a : Regular33 R) (sf : Squarefree n) (i : ℕ)
    {G : Field31} (g : G ∈ atLevel33 R n h (D.block n h i).k)
    (z : ∀ j, (D.block n h j).fits (D.block n h i).k → j ≠ i →
      ∀ x, pet32 (μ33 n) ((D.block n h j).φ x) G = 0) :
    ∀ F ∈ atLevel33 R n h (D.block n h i).k,
      pet32 (μ33 n) F G = pet32 (μ33 n) ((D.block n h i).φ ((D.block n h i).coeff F)) G := by
  let P := D.block n h i
  let Y := P.φ (P.coeff G)
  have y : Y ∈ atLevel33 R n h P.k := P.mem _
  have e := submem34 g y
  have zz : pet32 (μ33 n) (G-Y) (G-Y) = 0 := by
    apply D.vanishes sf e
    intro j w x
    rw [subpair34 a sf g y (D.fitmem n h j _ w x)]
    by_cases ij : j=i
    · subst j
      exact sub_eq_zero.mpr ((P.dual _ g x).trans (P.iso _ x).symm)
    have t := D.orth sf (show P.fits P.k from fun _ => rfl) w (Ne.symm ij) (P.coeff G) x
    rw [← swap33 n G,z j w ij x,star_zero,t,sub_zero]
  have u (F : Field31) (f : F ∈ atLevel33 R n h P.k) :
      pet32 (μ33 n) F G = pet32 (μ33 n) F Y := by
    have t := nullpair33 (cusp33 a).forms sf e zz F f
    have m : pet32 (μ33 n) (G-Y) F = 0 := by rw [← swap33,t,star_zero]
    rw [subpair34 a sf g y f,sub_eq_zero] at m
    rw [← swap33 n F G,← swap33 n F Y,m]
  intro F f
  rw [u F f,u _ (P.mem _)]
  exact (P.dual _ f _).trans (P.iso _ _).symm

theorem projectLift (a : Regular33 R) (sf : Squarefree (n*p)) (hp : p.Prime)
    (h : Bool) (i : ℕ) (b : Bool) (G : Field31)
    (g : G ∈ atLevel33 R n h (D.block n h i).k)
    (F : Field31) (eq : ∀ z, pull33 F z = pull33 (dilate31 (next33 b p) G) z) :
    (D.block (n*p) h i).coeff F =
      (D.block (n*p) h i).coeff (dilate31 (next33 b p) ((D.block n h i).φ ((D.block n h i).coeff G))) := by
  let P := D.block n h i
  let Q := D.block (n*p) h i
  have ek := D.weight n p sf hp h i
  let _ : Fact p.Prime := ⟨hp⟩
  have f : F ∈ atLevel33 R (n*p) h Q.k := by
    have t := (cusp33 a).up sf hp g b
    change pull33 F ∈ R h _ ∧ Autom33 _ _ _ (pull33 F)
    rw [funext eq];unfold Q;rw [← ek]
    exact t
  have y := (cusp33 a).up sf hp (P.mem (P.coeff G)) b
  unfold P at y
  rw [ek] at y
  apply ext_inner_left ℂ
  intro x
  obtain ⟨H,hH,w⟩ := down33 (cusp33 a).forms sf (Q.mem x) b
  have u : H ∈ atLevel33 R n h P.k := by unfold P;rw [ek];exact hH
  have t (V : Field31) (v : V ∈ atLevel33 R n h P.k) :
      pet32 (μ33 (n*p)) (dilate31 (next33 b p) V) (Q.φ x) = pet32 (μ33 n) V H := by
    apply w;unfold Q;rw [← ek];exact v
  rw [← Q.dual F f,← Q.dual _ y,petCongr34 _ _ eq,t G g,t _ (P.mem _)]
  apply D.residual a (left33 sf) i u _ G g
  intro j hj ne z
  have v := D.fitmem n h j _ hj z
  rw [← t _ v]
  obtain ⟨r,hr⟩ := D.up n p sf hp h j b z
  rw [petCongr34 _ _ hr]
  exact D.orth sf (show (D.block (n*p) h j).fits P.k from
    fun l => (D.weight n p sf hp h j).symm.trans (hj l))
      (show Q.fits P.k from fun _ => ek.symm) ne r x
end Resolution34

end Spec

end Estimate
end MX19
