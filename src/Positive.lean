import Bessel
import Entries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem diag_pos (T : ℝ) : 0 ≤ diagonalT T := by
  apply integral_nonneg
  intro t
  simp only [density,Real.tanh_eq_sinh_div_cosh,mul_assoc]
  have ht : 0 ≤ testT T t := by
    unfold testT
    exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun j _ => by positivity)
  apply div_nonneg _ (by positivity)
  apply mul_nonneg ht
  rw [← mul_div_assoc]
  apply div_nonneg _ (Real.cosh_pos _).le
  rcases le_total 0 t with ht'|ht'
  · exact mul_nonneg ht' (Real.sinh_nonneg_iff.mpr (by positivity))
  · exact mul_nonneg_of_nonpos_of_nonpos ht' (Real.sinh_nonpos_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ht'))

/-- The spectral parameter is ν = t², including negative ν. -/
def spectralTest (T ν : ℝ) :=
  Real.exp (-ν/T^2) * ∏ j ∈ range 41, (ν + ((j:ℝ)+1/2)^2)

theorem real_test (T t : ℝ) : spectralTest T (t^2) = testT T t := by
  simp [spectralTest,testT,div_pow,neg_div]

def floorT : ℝ := Real.exp (-1)*(1/5:ℝ)^41

theorem floorT_pos : 0 < floorT := by unfold floorT; positivity

theorem floor_le {T ν : ℝ} (ht : 1 ≤ T) (h : -(7/64)^2 ≤ ν ∧ ν ≤ T^2) :
    floorT ≤ spectralTest T ν := by
  have hp : 0 < T := by linarith
  have hb (j : ℕ) : 1/5 ≤ ν + ((j:ℝ)+1/2)^2 := by
    nlinarith [h.1, Nat.cast_nonneg (α:=ℝ) j]
  apply mul_le_mul _ _ (by positivity) (Real.exp_pos _).le
  · exact Real.exp_le_exp.mpr ((le_div_iff₀ (by positivity)).mpr (by linarith [h.2]))
  · simpa using prod_le_prod (s:=range 41) (f:=fun _ => (1/5:ℝ))
      (g:=fun j : ℕ => ν + ((j:ℝ)+1/2)^2) (fun _ _ => by norm_num) (fun i _ => hb i)

def tracedWeight (w ν : ℕ → ℝ) (T : ℝ) (i : ℕ) := w i * spectralTest T (ν i)

theorem moment_floor {T : ℝ} (ht : 1 ≤ T) {I : Finset ℕ} {ν w : ℕ → ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (hν : ∀ i ∈ I, -(7/64)^2 ≤ ν i ∧ ν i ≤ T^2)
    (D S : Finset ℕ) (eig : ℕ → ℕ → ℝ) (v : ℕ → ℂ) (p : Test) (Y : ℝ) (r : ℕ) (a : ℤ) :
    floorT * moment I D S w eig v p Y r a ≤
      moment I D S (tracedWeight w ν T) eig v p Y r a := by
  rw [moment,moment,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← mul_assoc,mul_comm floorT]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (floor_le ht (hν i hi)) (hw i hi)) (sq_nonneg _)
end MX18
