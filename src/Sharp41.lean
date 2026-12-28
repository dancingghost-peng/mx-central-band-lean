import Frob41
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
open scoped NNReal
variable {T a b r s : ℝ} {z w : ℂ}
theorem radius41 (hp : p.Prime) (h : Bool) : 1 ≤ (p:ℝ)^theta31 h :=
  Real.one_le_rpow (by exact_mod_cast hp.one_le) (by unfold theta31;split <;> norm_num)

theorem Piece34.goodIff41 {P : Piece34 U39 n h} {sf : Squarefree n}
    (E : P.Extra35 (cusp33 regular38) sf) :
    Piece34.Good36 E ↔ ∀ j (p : ℕ) (hp : p.Prime), ¬ p ∣ n →
      |E.primeValue j p hp| ≤ (p:ℝ)^theta31 h + ((p:ℝ)^theta31 h)⁻¹ := by
  exact ⟨fun b j p hp v => (pairIff41 (radius41 hp h)).mp (b j p hp v),
    fun b j p hp v => (pairIff41 (radius41 hp h)).mpr (b j p hp v)⟩

theorem weakFails41 (u : 1 < T) : |2*T| ≤ 2*T ∧ ¬ Pair41 T (2*T) := by
  have pos : 0 < T := by linarith
  rw [pairIff41 u.le,abs_of_pos (by positivity : 0 < 2*T)]
  have b : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ u.le
  exact ⟨le_rfl, by linarith⟩

theorem realCriterion41 (t : 1 ≤ T)
    (cap : ∀ x : ℝ, 1 < |x| → x+x⁻¹ = a → |x| ≤ T)
    (s : z+w = (a:ℂ)) (m : z*w = 1) : ‖z‖ ≤ T := by
  by_cases e : ‖z‖ ≤ 1
  · exact e.trans t
  have gt := not_le.mp e
  obtain ⟨j,k⟩ := realLarge41 s m gt
  have hz : (z.re:ℂ) = z := by rw [← Complex.re_add_im z];simp [j]
  have hw : (w.re:ℂ) = w := by rw [← Complex.re_add_im w];simp [k]
  rw [← hz,← hw] at s m
  rw [← hz,Complex.norm_real,Real.norm_eq_abs] at gt ⊢
  have mul : z.re*w.re = 1 := by exact_mod_cast m
  apply cap _ gt
  rw [inv_eq_of_mul_eq_one_right mul]
  exact_mod_cast s

theorem realTrace41 (t : 1 ≤ T) (cap : ∀ x : ℝ, 1 < |x| → x+x⁻¹ = a → |x| ≤ T) :
    |a| ≤ T+T⁻¹ := by
  obtain ⟨z,w,s,m⟩ := rootPair41 a
  exact Pair41.trace (by linarith) ⟨z,w,s,m,realCriterion41 t cap s m,
    realCriterion41 t cap ((add_comm _ _).trans s) ((mul_comm _ _).trans m)⟩
end Spec
end Estimate
end MX19
