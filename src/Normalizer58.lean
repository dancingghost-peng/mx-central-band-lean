import Cusp58
open Finset Filter
noncomputable section
namespace MX58
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX19.Family
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
open Real

variable {q R P A b M k s N Y B W : ℕ} {D : Finset ℕ} {Z : ℝ}

open scoped MatrixGroups UpperHalfPlane Modular Pointwise

theorem bez_cusp (l : Level N B W P A) :
    (W:ℤ)*Nat.gcdA W B + B*Nat.gcdB W B = 1 := by
  rw [←Nat.gcd_eq_gcd_ab,l.sep.symm.gcd_eq_one];norm_num

def matrixAL (l : Level N B W P A) : G33 :=
  ⟨!![1,-Nat.gcdA W B;(W:ℤ),(B:ℤ)*Nat.gcdB W B],by
    rw [Matrix.det_fin_two]
    change 1*((B:ℤ)*Nat.gcdB W B) - -Nat.gcdA W B * W = 1
    linear_combination bez_cusp l⟩

theorem exact_AL (l : Level N B W P A) : AL36 N B (matrixAL l) := by
  refine ⟨l.bp.ne',l.prod.symm ▸ dvd_mul_right B W,?_,dvd_mul_right _ _⟩
  change (N:ℤ) ∣ (B:ℤ)*W
  exact_mod_cast (show N ∣ B*W by rw [l.prod])

theorem al_geom (l : Level N B W P A) :
    Normal36 N (map36 l.bp.ne' (matrixAL l)) := (exact_AL l).geometry

theorem al_twice (l : Level N B W P A) {h : Bool} {k : ℕ} {f : ℍ → ℂ}
    (u : Autom33 N h k f) :
    act36 l.bp.ne' (matrixAL l) h k (act36 l.bp.ne' (matrixAL l) h k f) = f :=
  (exact_AL l).twice u

/-- Both sides are multiplied by sqrt B. The translation is +W^{-1}/B. -/
theorem al_scaling (l : Level N B W P A) :
    (!![1,-invK B W;(W:ℝ),(B:ℝ)*(Nat.gcdB W B:ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) *
    !![(B:ℝ),0;0,1] * !![1,invK B W/B;0,1] =
    !![(B:ℝ),0;(W:ℝ)*B,1] := by
  have h : 0 < (B:ℝ) := by exact_mod_cast l.bp
  have e : (W:ℝ)*invK B W + B*(Nat.gcdB W B:ℝ) = 1 := by
    unfold invK; exact_mod_cast bez_cusp l
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  all_goals
    field_simp
    first | ring1 | linear_combination e

end MX58
