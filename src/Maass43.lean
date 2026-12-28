import Gap43
import Hol43
import Spectral43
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

open Module Module.End
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace Energy43
variable {sf : Squarefree n} (A : Energy43 sf)

def col (ν : ℝ) : A.W ν →ₗᵢ[ℂ] L43 n :=
  (cuspK43 sf).subtypeₗᵢ.comp (A.W ν).subtypeₗᵢ

def pack (i : ℕ) (ν : ℝ) :
    Listed43 (V:=↥(A.W ν)) n false i (fun F => Eigen37 (1/4+ν) (pull33 F)) (A.col ν) := by
  have := A.mult ν
  refine list43 (V:=↥(A.W ν)) false i _ (A.col ν) ?_
  intro x ne
  have h : x.val ≠ 0 := fun e => ne (Subtype.ext e)
  obtain ⟨f,b,g,_⟩ := A.regular x.property h
  let v : sections43 n false 0 := ⟨f,g.atCusps.mem sf,g.auto⟩
  refine ⟨planeFn33 f,lift43 sf v,?_,?_⟩
  · rw [back33];exact g.equation
  · rw [Represents43,back33];exact b

def block (ν : ℕ → ℝ) (i : ℕ) := (A.pack i (ν i)).table

theorem nonempty {ν : ℕ → ℝ} (i : ℕ) :
    (A.block ν i).d ≠ 0 ↔ A.W (ν i) ≠ ⊥ := by
  have := A.mult (ν i)
  rw [block,(A.pack i (ν i)).dim,ne_eq,ne_eq,Submodule.finrank_eq_zero]

theorem count (K : Kim43) {ν : ℕ → ℝ} (inj : Function.Injective ν) (H : ℝ) :
    {i | (A.block ν i).d ≠ 0 ∧ ν i ≤ H^2}.Finite := by
  refine ((A.finite K H).preimage inj.injOn).subset ?_
  exact fun i h => ⟨(A.nonempty i).mp h.1,h.2⟩

theorem approx43 {ν : ℕ → ℝ} (covers : ∀ u : ℝ, A.W u ≠ ⊥ → u ∈ Set.range ν)
    (g : G ∈ finiteLevels38 n false k) {ε : ℝ} (he : 0 < ε) :
    ∃ (t : Finset ℕ) (c : ∀ i, Fin (A.block ν i).d → ℂ),
      (∫ z in region33 n, ‖pull33 G z -
         ∑ i ∈ t, ∑ j, c i j * pull33 ((A.block ν i).b j) z‖^2) < ε := by
  have g₀ : G ∈ U39 n false 0 := by
    rw [maass39 n 0 k]
    simpa only [finiteEq38,levelsEq38] using g
  let w : sections43 n false 0 := ⟨pull33 G,g₀⟩
  let x : cuspK43 sf := ⟨embed43 sf false 0 w,
    Submodule.le_topologicalClosure _ (show _ ∈ LinearMap.range (embed43 sf false 0) from ⟨w,rfl⟩)⟩
  have dx : Represents43 x.val G := (square43 sf w).coeFn_toLp
  obtain ⟨t,y,a⟩ := finiteApprox43 (fun i => A.W (ν i))
    (total43 (j:=A.j) A.compact ν covers) x he
  choose c d using fun i => (A.pack i (ν i)).full (y i)
  let f (i) := ∑ j, c i j • (A.block ν i).b j
  have r : Represents43 (∑ i ∈ t, (y i).val.val) (∑ i ∈ t, f i) :=
    repAdd43 t _ f d
  have lt : (∫ z in region33 n, ‖pull33 G z - pull33 (∑ i ∈ t, f i) z‖^2) < ε := by
    rw [repError43 dx r,← Submodule.coe_sum (cuspK43 sf) (fun i => (y i).val)]
    exact a
  refine ⟨t,c,?_⟩
  simp only [f,pull33,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at lt ⊢
  exact lt
end Energy43

end Spec
end Estimate
end MX19
