import Atlas26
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
variable {q R M H X s P r j : ℕ} {D S : Finset ℕ} {Y Z t ε K B W L E : ℝ}
variable {g : Test} {v w : ℕ → ℂ}

variable {hol : Bool} (o : Cusp q R M j hol ε K B W)
theorem first_column (one : ∀ i ∈ o.f.I, o.f.eig i 1 = 1) :
    ∑ i ∈ o.f.I, ‖o.f.a i‖^2 ≤
      (32*K*(1+1/(q:ℝ))) * ((2:ℝ)^j)^2 := by
  have h := (o.ls.dyadic (show 1 ≤ (1:ℕ) by decide)).block {1} (fun _ => 1) (1/2)
    le_rfl (by norm_num) (by simp)
  calc
    _ = ∑ i ∈ o.f.family.I, o.f.family.w i * ‖col {1} (fun _ => 1)
      (o.f.family.eig i)‖^2 := by
        apply sum_congr rfl
        intro i hi
        simp [Forms.family,col,one i hi]
    _ ≤ _ := h.trans (le_of_eq (by simp [lsPrice,regular];ring))

def fixedCost (q R M n : ℕ) (hol : Bool) (K ε : ℝ) :=
  ∑ d ∈ M.divisors, |Real.sqrt (ratio q R)*d/Real.sqrt M| *
      (price K ε M*((M:ℝ)/d)^(7/64:ℝ)) * (price K ε (n/d) * amp (n/d) hol)

theorem co_bound {n : ℕ} (hn : 0 < n) (i : ℕ) (hi : i ∈ o.f.I) :
    ‖fourier o.f R M o.old.xi i n‖ ≤
    ‖o.f.a i‖ * fixedCost q R M n hol K ε := by
  rw [fourier,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d hd
  have hk := o.ls.hk
  have ha := amp_nn (n/d) hol
  split
  · rename_i h
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    have hd' := Nat.div_pos (Nat.le_of_dvd hn h) (Nat.pos_of_mem_divisors hd)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (o.old.bm i hi d hd) (abs_nonneg _))
      (o.bound i hi _ hd') (abs_nonneg _) (by unfold price;positivity)
  · rw [norm_zero]
    unfold price
    positivity

end Spec

end Estimate
end MX19
