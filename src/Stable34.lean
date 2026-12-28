import Piece34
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

variable {U : CuspSpace32} {n p k : ℕ} {h : Bool} {F G : Field31}


theorem restrict34 {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (V : Submodule ℂ E) (T : ι → Module.End ℂ E)
    (a : ∀ i, (T i).IsSymmetric) (b : Pairwise (Function.onFun Commute T))
    (t : ∀ i, ∀ x ∈ V, T i x ∈ V) :
    ∃ B : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V, ∃ L : Fin (finrank ℂ V) → ι → ℝ,
      ∀ j i, T i (B j) = (L j i:ℂ) • (B j).val := by
  let D : ι → Module.End ℂ ↥V := fun i => (T i).restrict (t i)
  have hc : Pairwise (Function.onFun Commute D) := by
    intro i j ne
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (b ne) x.val
  obtain ⟨B,L,e⟩ := simultaneous34 (E:=↥V) (ι:=ι) D (fun i =>
    (a i).restrict_invariant (t i)) hc
  exact ⟨B,L,fun j i => congrArg Subtype.val (e j i)⟩

namespace Piece34
variable (P : Piece34 U n h)

theorem oldstable (a : Cusp33 U) (sf : Squarefree n) (i : Op34 n)
    (x : Vec34 P.d) (e : Atom34 U n h P.k (P.φ x)) : Atom34 U n h P.k (P.φ (P.T i x)) := by
  obtain ⟨m,r,rfl,hr,b,G,g,v⟩ := e
  have sm := left33 sf
  cases i with
  | none =>
    obtain ⟨H,u,t⟩ := a.fricke sm g
    refine ⟨m,r,rfl,hr,!b,H,u,?_⟩
    intro z
    have e := v (W33 sf.ne_zero z)
    rw [P.fricke sf.ne_zero] at e
    have nz : phase33 h P.k z ≠ 0 := by
      intro hn
      have l := unitphase33 h P.k z
      rw [hn,zero_mul] at l
      exact zero_ne_one l
    apply mul_left_cancel₀ nz
    rw [e]
    cases b
    · change pull33 (dilate31 1 G) _ = _ * pull33 (dilate31 r H) _
      rw [dilone33,wscale34 sf t]
    change pull33 (dilate31 r G) _ = _ * pull33 (dilate31 1 H) _
    rw [scaleW33 sf,t,dilone33]
  | some i =>
    obtain ⟨p,hp,cp⟩ := i
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨H,u,t⟩ := heckeClosure34 a sm (cp.of_dvd_left (dvd_mul_right _ _)) g
    refine ⟨m,r,rfl,hr,b,H,u,?_⟩
    intro z
    let d := next33 b r
    have dr : d ∣ r := by cases b;exact one_dvd _;exact dvd_refl _
    have nz := ne_zero_of_dvd_ne_zero hr.ne_zero dr
    have eq : action33 p (P.φ x) z = action33 p (dilate31 d G) z := by
      rw [action33,action33,zoomval33 hp.ne_zero,zoomval33 hp.ne_zero]
      simp_rw [v];rfl
    rw [P.hecke p cp,eq,hscale34 a.forms sm g nz
      (cp.of_dvd_left (dr.trans (dvd_mul_left _ _))),zoomval33 nz,t]

theorem inv (a : Cusp33 U) (sf : Squarefree n) (i : Op34 n) :
    ∀ x ∈ P.K, P.T i x ∈ P.K := by
  intro x hx y hy
  rw [← P.symmetric a sf i y x]
  exact hx _ (P.oldstable a sf i y hy)

abbrev Num := Fin (finrank ℂ P.K)
structure Choice where
  B : OrthonormalBasis P.Num ℂ P.K
  L : P.Num → Op34 n → ℝ
  ev : ∀ j i, P.T i (B j) = (L j i:ℂ) • (B j).val

set_option maxHeartbeats 240000 in
def choose (a : Cusp33 U) (sf : Squarefree n) : P.Choice := by
  have hi := restrict34 P.K P.T (P.symmetric a sf) P.commute (P.inv a sf)
  exact ⟨hi.choose,hi.choose_spec.choose,hi.choose_spec.choose_spec⟩
end Piece34

end Spec

end Estimate
end MX19
