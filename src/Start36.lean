import Extra36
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

theorem periodic36 (a : Regular33 R) (sf : Squarefree n)
    (v : F ∈ atLevel33 R n h k) : Period35 F := by
  intro y hy x
  let z (t : ℝ) : ℍ := ⟨⟨t,y⟩,hy⟩
  exact transval33 (cusp33 a).forms sf v (z:=z (x+1)) (w:=z x) 1 (by
    apply Complex.ext <;> simp [z])

theorem cont36 (c : Reg36 R) (v : F ∈ atLevel33 R n h k) : Cont35 F := by
  intro y hy
  let z (t : ℝ) : ℍ := ⟨⟨t,y⟩,hy⟩
  have u : Continuous z := by
    apply UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr
    change Continuous (fun t => (⟨t,y⟩:ℂ))
    have e : (fun t => (⟨t,y⟩:ℂ)) = (fun t : ℝ => (t:ℂ)+y*Complex.I) := by
      funext t
      apply Complex.ext <;> simp
    rw [e];fun_prop
  exact (c.cont _ v.1).comp u

structure First36 (P : Piece34 (atLevel33 R) n h) where
  first : P.K → ℂ
  shape : ∀ x : P.K, ∀ t : ℝ, 0 < t →
    scaled31 (P.φ x) 1 t = first x * shape31 h P.k P.ν t

namespace Modes36
variable {V : Resolution34 (atLevel33 R)} (D : Modes36 V)
    (a : Regular33 R) (c : Reg36 R) (sf : Squarefree n) (h : Bool) (i : ℕ)

def ops : ((V.spectrum a).block n h i).Extra35 (cusp33 a) sf :=
  Piece34.extra36 a (L:=fun j => (D.lift a c sf h i j).choose)
    (fun j => (D.lift a c sf h i j).choose_spec)

def initial (B : First36 ((V.spectrum a).block n h i)) : (D.ops a c sf h i).Raw where
  periodic x := periodic36 a sf ((V.block n h i).mem x.val)
  cont x := cont36 c ((V.block n h i).mem x.val)
  first := B.first
  shape := B.shape
  bad := Piece34.atBad36 a (P:=(V.spectrum a).block n h i) (sf:=sf)
    (L:=fun j => (D.lift a c sf h i j).choose)
    (fun j => (D.lift a c sf h i j).choose_spec) c
end Modes36

end Spec

end Estimate
end MX19
