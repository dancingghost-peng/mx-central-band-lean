import Project34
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

theorem atom (a : Regular33 R) (i : ℕ) (F : Field31)
    (u : Atom34 (atLevel33 R) n h (D.block n h i).k F) :
    Atom34 (atLevel33 R) n h (D.block n h i).k
      ((D.block n h i).φ ((D.block n h i).coeff F)) := by
  obtain ⟨m,r,rfl,hr,b,G,g,t⟩ := u
  let P := D.block m h i
  let Q := D.block (m*r) h i
  refine ⟨m,r,rfl,hr,b,?_⟩
  by_cases sf : Squarefree (m*r)
  · have ek := D.weight m r sf hr h i
    rw [← ek] at g
    refine ⟨P.φ (P.coeff G),by rw [← ek];exact P.mem _,?_⟩
    rw [D.projectLift a sf hr h i b G g F t]
    obtain ⟨y,ey⟩ := D.up m r sf hr h i b (P.coeff G)
    have mem := (cusp33 a).up sf hr (P.mem (P.coeff G)) b
    unfold P at mem
    rw [ek] at mem
    have e : Q.coeff (dilate31 (next33 b r) (P.φ (P.coeff G))) = y := by
      apply ext_inner_left ℂ
      intro x
      rw [← Q.dual _ mem,petCongr34 _ _ ey,Q.iso]
    intro z
    exact (congrArg (fun x => pull33 (Q.φ x) z) e).trans (ey z).symm
  have v : Q.coeff F = 0 := by
    have t : ⟪Q.coeff F,Q.coeff F⟫ = 0 := by
      rw [← Q.iso,μ33,Ω33,pet33,region33,dif_neg sf,setIntegral_empty]
    exact inner_self_eq_zero.mp t
  have zero : (0 : Field31) ∈ atLevel33 R m h Q.k := by
    refine ⟨(R h Q.k).zero_mem,?_⟩
    intro l hl z
    change (0:ℂ) = _ * 0
    rw [mul_zero]
  refine ⟨0,zero,?_⟩
  intro z
  change pull33 (Q.φ (Q.coeff F)) z = _
  rw [v,map_zero];rfl

def spectrum (a : Regular33 R) : Spectrum34 (atLevel33 R) where
  a := cusp33 a
  maass := D.maass
  block n h i := { k := (D.block n h i).k
                   ν := (D.block n h i).ν
                   d := (D.block n h i).d
                   φ := (D.block n h i).φ
                   mem := (D.block n h i).mem
                   iso := (D.block n h i).iso
                   coeff := (D.block n h i).coeff
                   dual := (D.block n h i).dual
                   atom := D.atom a i
                   T := (D.block n h i).T
                   commute := (D.block n h i).commute
                   hecke := (D.block n h i).hecke
                   fricke := (D.block n h i).fricke }
  finite := D.finite
  bounds := D.bounds
  orth := D.orth
  resolve := D.resolve
end Resolution34

set_option maxRecDepth 26000 in
theorem joint_eight34 {R : Ambient33}
    (a : Regular33 R) (V : Resolution34 (atLevel33 R))
    (C : Charts34 (V.spectrum a)) (B : Rankin34 (V.spectrum a) C)
    (A : Literature32 ((V.spectrum a).seeds C) Ω33 (atLevel33 R)) {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (D₀ : ℝ) (hD : 1 ≤ D₀) (q₀ : Test) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z K₀ J B₀ F₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hx : (X:ℝ) ≤ 2*H) (_hj : 0 < J) (_hJ : J^2 ≤ 2*P)
    (_hr : 0 ≤ B₀*F₀)
    (_hR : (K₀*P)^2/X ≤ (H:ℝ)^(ε/3)*(B₀*F₀)) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (_hs : sgn=1 ∨ sgn= -1)
    (p : Test)
    (_fit : Fit p H (ε/3) D₀ (((K₀*P)^2/X)/(Z*Y)))
    (_tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c))
    (_cut : ∀ x, cutoff (Real.exp x) = p.f x),
    ‖seven (s*P) X sgn D S v (axisWeight g Y r l) φ‖ ≤
      (H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z := by
  have t := (V.spectrum a).joint C B
  exact global_eight33 a t.1 t.2 A heps mother g D₀ hD q₀

end Spec

end Estimate
end MX19
