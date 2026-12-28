import Space43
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
theorem repSum43 {ι : Type} [Countable ι] (t : Finset ι)
    (u : ι → L43 n) (F : ι → Field31) (a : ι → ℂ)
    (e : ∀ i, Represents43 (u i) (F i)) :
    Represents43 (∑ i ∈ t, a i • u i) (∑ i ∈ t, a i • F i) := by
  have b (i) : (fun z => (a i • u i : L43 n) z) =ᵐ[area43 n]
      (fun z => a i * pull33 (F i) z) := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [e i] with z hz
    exact congrArg (fun x : ℂ => a i * x) hz
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr b] with z hz
  simp only [pull33,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hz ⊢
  exact sum_congr rfl fun i _ => hz i

theorem repAdd43 (t : Finset ℕ) (u : ℕ → L43 n) (F : ℕ → Field31)
    (e : ∀ i, Represents43 (u i) (F i)) :
    Represents43 (∑ i ∈ t, u i) (∑ i ∈ t, F i) := by
  simpa using repSum43 t u F (fun _ => 1) e

theorem repError43 {x y : L43 n} (a : Represents43 x F) (b : Represents43 y G) :
    (∫ z in region33 n, ‖pull33 F z - pull33 G z‖^2) = ‖x-y‖^2 :=
  error43 ((Lp.coeFn_sub x y).trans (a.sub b))

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure Listed43 (n : ℕ) (h : Bool) (i : ℕ) (P : Field31 → Prop)
    (I : V →ₗᵢ[ℂ] L43 n) where
  table : Basis39 n h i
  dim : table.d = Module.finrank ℂ V
  valid : ∀ j, P (table.b j)
  full : ∀ x : V, ∃ a : Fin table.d → ℂ,
    Represents43 (I x) (∑ j, a j • table.b j)

def list43 [FiniteDimensional ℂ V] (h : Bool) (i : ℕ) (P : Field31 → Prop)
    (I : V →ₗᵢ[ℂ] L43 n)
    (r : ∀ x : V, x ≠ 0 → ∃ F : Field31,
      F ∈ finiteLevels38 n h (key39 h i) ∧ P F ∧ Represents43 (I x) F) :
    Listed43 n h i P I := by
  let b := stdOrthonormalBasis ℂ V
  let F j := (r (b j) (b.orthonormal.ne_zero j)).choose
  have v (j) : F j ∈ finiteLevels38 n h (key39 h i) ∧ P (F j) ∧ Represents43 (I (b j)) (F j) :=
    (r (b j) (b.orthonormal.ne_zero j)).choose_spec
  have g (j k) : pet32 (μ33 n) (F j) (F k) = if j=k then 1 else 0 := by
    rw [gram43 (v j).2.2 (v k).2.2,I.inner_map_map,orthonormal_iff_ite.mp b.orthonormal]
    by_cases e : j = k
    · simp [e]
    · simp [e,Ne.symm e]
  refine ⟨⟨Module.finrank ℂ V,F,fun j => (v j).1,g⟩,rfl,fun j => (v j).2.1,?_⟩
  intro x
  refine ⟨fun j => b.repr x j,?_⟩
  have a := repSum43 univ (fun j => I (b j)) F (fun j => b.repr x j) (fun j => (v j).2.2)
  simp_rw [← map_smul,← map_sum,b.sum_repr] at a
  exact a

def empty43 (n : ℕ) (h : Bool) (i : ℕ) : Basis39 n h i :=
  ⟨0,Fin.elim0,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩

end Spec
end Estimate
end MX19
