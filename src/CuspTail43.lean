import Rellich43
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
def cut43 (u : L43 n) (a : ℍ → ℝ) (m : Measurable a) (Y : ℝ) : L43 n :=
  let S := {z : ℍ | a z ≤ Y}
  ((Lp.memLp u).indicator (measurableSet_le m measurable_const)).toLp
    (S.indicator (u : ℍ → ℂ))

def mass43 (u : L43 n) (a : ℍ → ℝ) (z : ℍ) := (a z * ‖u z‖)^2

theorem cuspTail43 (u : L43 n) {a : ℍ → ℝ} (m : Measurable a)
    {Y : ℝ} (hy : 1 ≤ Y) (l : Integrable (mass43 u a) (area43 n)) :
    (Y * dist u (cut43 u a m Y))^2 ≤ ∫ z, mass43 u a z ∂area43 n := by
  let S := {z : ℍ | a z ≤ Y}
  let f := (u : ℍ → ℂ) - S.indicator (u : ℍ → ℂ)
  have b : MemLp (S.indicator (u : ℍ → ℂ)) 2 (area43 n) :=
    (Lp.memLp u).indicator (measurableSet_le m measurable_const)
  have w : MemLp f (↑(2:ℕ) : ℝ≥0∞) (area43 n) := by
    simpa only [Nat.cast_ofNat] using (Lp.memLp u).sub b
  have e : ((u - cut43 u a m Y : L43 n) : ℍ → ℂ) =ᵐ[area43 n] f :=
    (Lp.coeFn_sub _ _).trans (EventuallyEq.rfl.sub b.coeFn_toLp)
  rw [dist_eq_norm,mul_pow,← error43 e,← integral_const_mul]
  apply integral_mono ((w.integrable_norm_pow (by decide)).const_mul _) l
  intro z
  by_cases s : a z ≤ Y
  · simp [f,S,s,mass43]
    exact sq_nonneg _
  · change Y^2 * ‖f z‖^2 ≤ (a z * ‖u z‖)^2
    rw [show f z = u z by simp [f,S,s],mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [lt_of_not_ge s]) (sq_nonneg _)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
structure Truncate43 {sf : Squarefree n} (j : V →L[ℂ] cuspK43 sf) where
  height : ℍ → ℝ
  measurable : Measurable height
  rellich : ∀ Y : ℝ, 1 ≤ Y →
    TotallyBounded ((fun x => cut43 (j x).val height measurable Y) '' Metric.closedBall 0 1)
  poincare : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ Metric.closedBall (0:V) 1,
    Integrable (mass43 (j x).val height) (area43 n) ∧
    (∫ z, mass43 (j x).val height z ∂area43 n) ≤ B^2

theorem Truncate43.compact {sf : Squarefree n} {j : V →L[ℂ] cuspK43 sf}
    (p : Truncate43 j) : IsCompactOperator j := by
  apply Ends43.compact (ι:=(cuspK43 sf).subtypeₗᵢ)
  refine ⟨(cuspK43 sf).subtypeₗᵢ.isometry,?_⟩
  obtain ⟨B,b,h⟩ := p.poincare
  exact ⟨B,b,fun Y hy => ⟨_,p.rellich Y hy,fun x hx =>
    (cuspTail43 (j x).val p.measurable hy (h x hx).1).trans (h x hx).2⟩⟩

end Spec
end Estimate
end MX19
