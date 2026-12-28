import Finite38
import Blocks37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}

abbrev U39 := atLevel33 cusp38
def key39 (h : Bool) (i : ℕ) := if h then i else 0
def fits39 (h : Bool) (i k : ℕ) := h = true → key39 h i = k

theorem maass39 (n k l : ℕ) : U39 n false k = U39 n false l := by
  have e (k l : ℕ) (f : ℍ → ℂ) (v : f ∈ cusp38 false k) : f ∈ cusp38 false l := by
    intro b
    have t := chart38 v b
    have r : Slash33 false l b f = Slash33 false k b f := by
      funext z
      simp [Slash33,phase33]
    rw [r]
    exact ⟨t.cont,t.fall,t.osc,by simp,by simp⟩
  have a (k l : ℕ) (f : ℍ → ℂ) (v : Autom33 n false k f) : Autom33 n false l f := by
    intro b hb z
    simpa only [phase33,Bool.false_eq_true,if_false] using v b hb z
  exact Set.ext (fun _ => ⟨fun u => ⟨e _ _ _ u.1,a _ _ _ u.2⟩,
    fun u => ⟨e _ _ _ u.1,a _ _ _ u.2⟩⟩)

structure Frame39 (n : ℕ) (h : Bool) (i : ℕ) where
  d : ℕ
  φ : Vec34 d →ₗ[ℂ] Field31
  member : ∀ x, φ x ∈ finiteLevels38 n h (key39 h i)
  iso : ∀ x y, pet32 (μ33 n) (φ x) (φ y) = ⟪y,x⟫

namespace Frame39
variable (P : Frame39 n h i)
theorem mem (x : Vec34 P.d) : P.φ x ∈ U39 n h (key39 h i) := by
  simpa only [finiteEq38,levelsEq38] using P.member x

theorem fit (w : fits39 h i k) (x : Vec34 P.d) : P.φ x ∈ U39 n h k := by
  cases h
  · rw [maass39 n k (key39 false i)]; exact P.mem _
  · rw [← w rfl];exact P.mem _

def view : Vec34 P.d →ₗ[ℂ] (ℍ → ℂ) where
  toFun x := pull33 (P.φ x)
  map_add' := by intro x y;rw [map_add];rfl
  map_smul' := by intro a x;rw [map_smul];rfl

theorem inj : Function.Injective P.view := by
  intro x y e
  apply ext_inner_left ℂ
  intro z
  rw [← P.iso,← P.iso]
  exact petCongr34 _ _ (congrFun e)

theorem nonzero (u : P.d ≠ 0) : ∃ x z, pull33 (P.φ x) z ≠ 0 := by
  let a : Fin P.d := ⟨0,Nat.pos_of_ne_zero u⟩
  let x : Vec34 P.d := WithLp.toLp 2 (fun _ : Fin P.d => (1:ℂ))
  refine ⟨x,?_⟩
  by_contra! v
  have e : P.view x = P.view 0 := by rw [map_zero];exact funext v
  exact one_ne_zero (congrArg (fun t : Vec34 P.d => t a) (P.inj e))

theorem empty (u : ¬ Squarefree n) (x : Vec34 P.d) : x = 0 := by
  suffices e : ⟪x,x⟫ = 0 from inner_self_eq_zero.mp e
  rw [← P.iso,μ33,Ω33,pet33,region33,dif_neg u]
  simp

theorem valid (P : Frame39 n true i) (u : P.d ≠ 0) : 2 ≤ i ∧ Even i := by
  obtain ⟨x,z,nz⟩ := P.nonzero u
  by_contra b
  exact nz ((base38 (P.mem x).1).weight rfl b z)
end Frame39

/- Spectral data before introducing any Hecke or Fricke operator. -/
structure Decomp39 where
  B : ∀ n h i, Frame39 n h i
  ν : ℕ → ℝ
  distinct : Function.Injective ν
  count : ∀ n, Squarefree n → ∀ A : ℝ, {i | (B n false i).d ≠ 0 ∧ ν i ≤ A^2}.Finite
  bound : ∀ {n}, Squarefree n → ∀ i, (B n false i).d ≠ 0 → -(7/64)^2 ≤ ν i
  eqn : ∀ {n}, Squarefree n → ∀ i, (B n false i).d ≠ 0 →
    ∀ x, Eigen37 (1/4+ν i) (pull33 ((B n false i).φ x))
  dense : ∀ {n}, Squarefree n → ∀ {h k G}, G ∈ finiteLevels38 n h k →
    ∀ ε : ℝ, 0 < ε → ∃ (t : Finset ℕ) (x : ∀ i, Vec34 (B n h i).d),
    (∀ i ∈ t, fits39 h i k) ∧
    (∫ z in region33 n, ‖pull33 G z - ∑ i ∈ t, pull33 ((B n h i).φ (x i)) z‖^2) < ε

end Spec
end Estimate
end MX19
