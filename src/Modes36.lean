import Radial36
import Transform36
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

theorem revIso36 : Isometry rev36 := by
  apply Isometry.of_dist_eq
  intro z w
  have t (x : ℍ) : (rev36 x).im = x.im := by
    change (rev36 x:ℂ).im = (x:ℂ).im
    rw [revval36];simp
  rw [UpperHalfPlane.dist_eq,UpperHalfPlane.dist_eq,t,t,revval36,revval36,dist_neg_neg,
    dist_eq_norm,dist_eq_norm,← star_sub,norm_star]

theorem mapIso36 (hq : q ≠ 0) (g : G33) : Isometry (map36 hq g) := by
  have z : zoom33 hq = (fun z : ℍ => (⟨(q:ℝ),by positivity⟩ : {x : ℝ // 0<x}) • z) := by
    funext x
    apply UpperHalfPlane.ext
    simp [zoom33]
  exact (gIso36 g).comp (show Isometry (zoom33 hq) by rw [z];exact UpperHalfPlane.isometry_pos_mul _)

theorem radialCov36 {T : ℍ → ℍ} (v : Normal36 n T) (u : Isometry T)
    (t : ℝ) (f : ℍ → ℂ) (z : ℍ) :
    radial36 t (f ∘ T) z = radial36 t f (T z) := by
  rw [radial36,radial36,← u.preimage_ball z t]
  exact v.mp.setIntegral_preimage_emb v.emb _ _

theorem radialMove36 (sf : Squarefree n) (i : Bad35 n) (t x : ℝ)
    (e : ∀ z, radial36 t f z = x * f z) :
    ∀ z, radial36 t (transform36 sf false k i f) z = x * transform36 sf false k i f z := by
  intro z
  cases i with
  | none => exact (radialCov36 (revGeom36 n) revIso36 t f z).trans (e _)
  | some p =>
    let u := repSpec36 sf p
    have t₁ : transform36 sf false k (some p) f = f ∘ map36 u.nz (rep36 sf p) := by
      funext w
      change act36 u.nz _ _ _ _ w = _
      simp [act36,Slash33,phase33,map36]
    rw [t₁,radialCov36 u.geometry (mapIso36 _ _) t f z,e];rfl

structure Modes36 (V : Resolution34 (atLevel33 R)) where
  hol : ∀ {n}, Squarefree n → ∀ {i j},
    (V.block n true i).d ≠ 0 → (V.block n true j).d ≠ 0 →
    (V.block n true i).k = (V.block n true j).k → i=j
  σ : ℕ → ℕ → ℝ → ℝ
  mean : ∀ {n}, Squarefree n → ∀ i x t, 0 < t → t < 1 → ∀ z,
    radial36 t (pull33 ((V.block n false i).φ x)) z =
      σ n i t * pull33 ((V.block n false i).φ x) z
  sep : ∀ {n}, Squarefree n → ∀ {i j},
    (V.block n false i).d ≠ 0 → (V.block n false j).d ≠ 0 →
    i ≠ j → ∃ t : ℝ, 0 < t ∧ t < 1 ∧ σ n i t ≠ σ n j t

end Spec

end Estimate
end MX19
