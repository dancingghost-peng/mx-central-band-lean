import Table35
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

namespace Refined35
variable {S : Spectrum34 U} (T : Refined35 S)

theorem pieceExpansion (sf : Squarefree n) {k : ℕ} {G : Field31} (g : New33 U n h k G)
    {i : ℕ} (f : (S.block n h i).fits k) :
    ∃ c : (S.block n h i).Num → ℂ,
      ∀ z, pull33 ((S.block n h i).φ ((S.block n h i).coeff G)) z =
        ∑ j, c j * pull33 (T.form sf (h:=h) ⟨i,j⟩) z := by
  let P := S.block n h i
  have u := P.projK ((P.fitNew S.maass f G).mpr g)
  let x : P.K := ⟨P.coeff G,u⟩
  let B := (T.pick sf h i).B
  refine ⟨fun j => B.repr x j,?_⟩
  intro z
  let q : P.K →ₗ[ℂ] ℂ :=
    { toFun := fun y => pull33 (P.φ y.val) z
      map_add' := by
        intro b c
        rw [Submodule.coe_add,map_add]
        rfl
      map_smul' := by
        intro c y
        rw [Submodule.coe_smul,map_smul]
        rfl }
  have t := congrArg q (B.sum_repr x)
  rw [map_sum] at t
  simp only [map_smul,smul_eq_mul] at t
  exact t.symm

theorem approximation (sf : Squarefree n) {k : ℕ} {G : Field31} (g : New33 U n h k G)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (t : Finset ℕ) (c : ℕ → ℂ), (∀ i ∈ t, rightWeight32 (T.seeds) n h k i) ∧
      (∫ z in region33 n, ‖pull33 G z - pull33 (combo33 t c (T.seeds n h).F) z‖^2) < ε := by
  obtain ⟨t,w,lt⟩ := S.resolve sf g.1 ε he
  have aux (i : ℕ) : ∃ c : (S.block n h i).Num → ℂ, i ∈ t →
      ∀ z, pull33 ((S.block n h i).φ ((S.block n h i).coeff G)) z =
        ∑ j, c j * pull33 (T.form sf (h:=h) ⟨i,j⟩) z := by
    by_cases hi : i ∈ t
    · obtain ⟨c,q⟩ := T.pieceExpansion sf g (w i hi)
      exact ⟨c,fun _ => q⟩
    exact ⟨0,fun a => (hi a).elim⟩
  choose c hc using aux
  let T₀ : Finset (S.I n h) := t.sigma (fun _ => Finset.univ)
  let y : S.I n h → ℂ := fun j => c j.1 j.2
  let v := Function.extend S.code y (fun _ => 0)
  refine ⟨T₀.image S.code,v,?_,?_⟩
  · intro m hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
    exact (T.rights sf i k).mpr (w i.1 (Finset.mem_sigma.mp hi).1)
  have e (z : ℍ) :
      pull33 (combo33 (T₀.image S.code) v (T.seeds n h).F) z =
      ∑ i ∈ t, pull33 ((S.block n h i).φ ((S.block n h i).coeff G)) z := by
    change (∑ j ∈ T₀.image S.code, v j * pull33 ((T.seeds n h).F j) z) = _
    rw [Finset.sum_image S.inj.injOn,Finset.sum_sigma]
    apply sum_congr rfl
    intro i hi
    rw [hc i hi z]
    apply sum_congr rfl
    intro j _
    rw [T.fcode sf]
    have u : v (S.code (n:=n) (h:=h) ⟨i,j⟩) = c i j := S.inj.extend_apply y _ _
    rw [u]
  simp_rw [e]
  exact lt

theorem fresh : Fresh33 (T.seeds) U where
  prim := by
    intro n sf h k j v
    obtain ⟨i,rfl,u⟩ := T.listed v
    rw [T.fcode sf]
    exact ((S.block n h i.1).fitNew S.maass u _).mp
      ((S.block n h i.1).isNew S.a sf (T.vec sf i))
  norm := by
    intro n sf h j v
    obtain ⟨_,i,rfl⟩ := (show S.live n h j from v.1)
    rw [T.fcode sf]
    exact T.norm sf i
  approx := by
    intro n sf h k G g ε he
    exact T.approximation sf g ε he

theorem family : Family35 T.seeds U where
  fresh := T.fresh
  hecke sf _ _ t := T.primes sf t
  orth := by
    intro q sf h k f g hf hg ne
    obtain ⟨x,rfl,hx⟩ := T.listed hf
    obtain ⟨y,rfl,hy⟩ := T.listed hg
    rw [T.fcode sf,T.fcode sf]
    exact T.ortho sf x y k hx hy (fun e => ne (by rw [e]))

theorem certified : Certified32 T.seeds Ω33 U :=
  certify32 (inputs35 S.a T.family).1 (inputs35 S.a T.family).2

end Refined35

set_option maxRecDepth 26000 in
theorem refined_eight35 {R : Ambient33}
    (a : Regular33 R) (V : Resolution34 (atLevel33 R))
    (T : Refined35 (V.spectrum a))
    (A : Literature32 T.seeds Ω33 (atLevel33 R)) {ε : ℝ} (heps : 0 < ε) (mother g : Test)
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
  have t := inputs35 (cusp33 a) T.family
  exact basis_eight32 t.1 t.2 A heps mother g D₀ hD q₀

end Spec

end Estimate
end MX19
