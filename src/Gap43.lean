import Weak43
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
namespace Energy43
variable {sf : Squarefree n} (A : Energy43 sf)

abbrev R := resolvent43 A.j
abbrev W (ν : ℝ) := eigenspace A.R.toLinearMap (pole43 ν)

theorem compact : IsCompactOperator A.R := compactResolvent43 A.localData.compact

theorem regular {ν : ℝ} {x : cuspK43 sf} (hx : x ∈ A.W ν) (ne : x ≠ 0) :
    ∃ f : ℍ → ℂ, (x.val : ℍ → ℂ) =ᵐ[area43 n] f ∧
    Regular43 n (1/4+ν) f ∧ f ≠ 0 ∧ 0 < 1/4+ν := by
  obtain ⟨y,r,w⟩ := toWeak43 A.dense (x:=x) (ν:=ν) ⟨hx,ne⟩
  obtain ⟨f,e,g⟩ := A.elliptic y _ w
  have a : (x.val : ℍ → ℂ) =ᵐ[area43 n] f := r ▸ e
  have b : f ≠ 0 := by
    intro bad
    apply ne
    apply Subtype.ext
    apply Lp.ext
    rw [bad] at a
    exact a.trans (Lp.coeFn_zero _ _ _).symm
  refine ⟨f,a,g,b,?_⟩
  have s : ‖A.j y‖^2 < ‖y‖^2 := by
    by_contra! bad
    exact b (constantZero43 sf g (A.degenerate y bad f g.auto g.cont e))
  have u : ‖y‖^2 = (1+(1/4+ν)) * ‖A.j y‖^2 := by
    apply Complex.ofReal_injective
    have p : ⟪y,y⟫ = (‖y‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
    have q : ⟪A.j y,A.j y⟫ = (‖A.j y‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
    rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,← p,← q]
    exact w y
  by_contra! bad
  nlinarith [mul_nonpos_of_nonpos_of_nonneg bad (sq_nonneg ‖A.j y‖)]

theorem gap (K : Kim43) {ν : ℝ} (h : A.W ν ≠ ⊥) : -(7/64)^2 ≤ ν := by
  obtain ⟨x,m,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨f,a,g,b,u⟩ := A.regular m ne
  have l : MemLp f 2 (area43 n) := (Lp.memLp x.val).ae_eq a
  have e := K sf g.auto l g.cont b g.equation u
  linarith

theorem mult (ν : ℝ) : FiniteDimensional ℂ (A.W ν) := by
  by_cases h : A.W ν = ⊥
  · rw [h];infer_instance
  exact ContinuousLinearMap.finite_dimensional_eigenspace A.compact _
    (noZero43 A.dense (hasEigenvalue_iff.mpr h))

theorem finite (K : Kim43) (H : ℝ) :
    {ν : ℝ | A.W ν ≠ ⊥ ∧ ν ≤ H^2}.Finite := by
  have p : 0 < 5/4+H^2 := by positivity
  have s := compactCut43 A.compact (symmetric43 A.j) (inv_pos.mpr p)
  refine (s.preimage poleInj43.injOn).subset ?_
  rintro ν ⟨h,b⟩
  refine ⟨hasEigenvalue_iff.mpr h,?_⟩
  have q : 0 < 5/4+ν := by linarith [A.gap K h]
  rw [pole43,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q]
  exact (inv_le_inv₀ p q).mpr (by linarith)

end Energy43

end Spec
end Estimate
end MX19
