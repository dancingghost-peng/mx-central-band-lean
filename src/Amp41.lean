import Overlap41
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
def chunk41 (R : Finset ℕ) (Q : ℕ) (a : ℕ → ℂ) (g : ℕ → ℝ) (b : ℕ) : ℂ :=
  ((hits41 R Q b).card:ℂ)*g b*a b

def amp41 (R : Finset ℕ) (Q : ℕ) (a : ℕ → ℂ) (g : ℕ → ℝ) : ℂ :=
  ∑ b ∈ Finset.range (2*Q^8+1), chunk41 R Q a g b

theorem ampExpand41 (R : Finset ℕ) (Q : ℕ) (a : ℕ → ℂ) (g : ℕ → ℝ) :
    amp41 R Q a g =
      ∑ q ∈ R, ∑ b ∈ Finset.range (2*Q^8+1),
        if b^2 ≡ (Q^8)^2 [MOD q] then (g b:ℂ)*a b else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul,chunk41,hits41,mul_assoc]

theorem ampLower41 {R : Finset ℕ} {Q : ℕ} (u : 4 < Q)
    (pr : ∀ q ∈ R, Nat.Prime q ∧ Q ≤ q) (a : ℕ → ℂ) (g : ℕ → ℝ)
    (e : g (Q^8) = 1) (bnd : ∀ t, |g t| ≤ 1) :
    R.card * ‖a (Q^8)‖ ≤ ‖amp41 R Q a g‖ +
       16 * ∑ b ∈ Finset.range (2*Q^8+1), ‖a b‖ := by
  let I := Finset.range (2*Q^8+1)
  let S := ∑ b ∈ I.erase (Q^8), chunk41 R Q a g b
  have v : Q^8 ∈ I := mem_range.mpr (by omega)
  have h : S + (R.card:ℂ)*a (Q^8) = amp41 R Q a g := by
    have t := sum_erase_add I (chunk41 R Q a g) v
    simpa only [S,amp41,I,chunk41,hitDiag41,e,Complex.ofReal_one,mul_one] using t
  have w : ‖S‖ ≤ 16 * ∑ b ∈ I, ‖a b‖ := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (erase_subset (Q^8) I) (fun i _ _ => by positivity)))
    refine sum_le_sum fun b hb => ?_
    obtain ⟨ne,t⟩ := mem_erase.mp hb
    have z := hitOff41 u pr (Nat.le_of_lt_succ (mem_range.mp t)) ne
    rw [chunk41,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (le_trans (mul_le_of_le_one_right (by positivity) (bnd _)) ?_)
      (norm_nonneg _)
    exact_mod_cast z
  have c := (norm_sub_le (amp41 R Q a g) S).trans (add_le_add le_rfl w)
  rw [← h,add_sub_cancel_left,norm_mul,Complex.norm_natCast,h] at c
  exact c
end Spec
end Estimate
end MX19
