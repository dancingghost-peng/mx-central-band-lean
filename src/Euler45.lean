import Residue45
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
open DirichletCharacter
variable {N b l d : ℕ}

variable {a : ℕ → ℂ}

def elem45 (z : Fin m → ℂ) (j : Fin (m+1)) : ℂ :=
  ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard j.val, ∏ i ∈ U, -z i

theorem elementary45 (z : Fin m → ℂ) (u : ∀ i, ‖z i‖ ≤ (q:ℝ)) (j : Fin (m+1)) :
    ‖elem45 z j‖ ≤ (2:ℝ)^m * (q:ℝ)^j.val := by
  let T := (Finset.univ : Finset (Fin m)).powersetCard j.val
  have count : T.card ≤ 2^m := by
    have h : T ⊆ (Finset.univ : Finset (Fin m)).powerset := by
      intro U _
      exact Finset.mem_powerset.mpr (subset_univ _)
    simpa using Finset.card_le_card h
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _U ∈ T, (q:ℝ)^j.val := by
      refine sum_le_sum fun U h => ?_
      rw [norm_prod]
      have e : U.card = j.val := (Finset.mem_powersetCard.mp h).2
      have w : (∏ i ∈ U, ‖-z i‖) ≤ ∏ _i ∈ U, (q:ℝ) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => by simpa using u i)
      simpa [e] using w
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

/-- Coefficient identity obtained by multiplying out the inverse Euler factor.
The roots here are pairwise products, with repetitions permitted. -/
structure Euler45 (a : ℕ → ℂ) (q m : ℕ) [Fact q.Prime] where
  z : Fin m → ℂ
  unit : ∀ i, ‖z i‖ ≤ (q:ℝ)
  identity : ∀ b : ℕ, (1:Char45 q) b * a b =
    ∑ j, elem45 z j * (if q^j.val ∣ b then a (b/q^j.val) else 0)

def Euler45.remove [Fact q.Prime] (E : Euler45 a q m) : Remove45 a q m :=
  ⟨elem45 E.z,elementary45 E.z E.unit,E.identity⟩

end Spec
end Estimate
end MX19
