import Abel54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real

variable {n j l Q : ℕ} {D : ℝ} {g : ℝ → ℂ}
def cf (Q l n : ℕ) (g : ℝ → ℂ) (j : ℕ) := slice Q l n j g (block Q)/(n:ℂ)

theorem inversion (hn : 5*Q < n) (l : ℕ) (g : ℝ → ℂ) {q : ℕ} (hq : q < n) :
    (if q ∈ block Q ∧ l ∣ q then g (q/(Q:ℝ)) else 0) =
      ∑ j ∈ range n, cf Q l n g j * (𝐞 ((j:ℝ)*q/n):ℂ) := by
  have hp : 0 < n := by omega
  let F (r : ℕ) := if l ∣ r then g (r/(Q:ℝ)) else 0
  let ch (r j : ℕ) : ℂ := 𝐞 ((((q:ℤ)-r:ℤ):ℝ)*j/n)
  have he (j : ℕ) : cf Q l n g j * (𝐞 ((j:ℝ)*q/n):ℂ) =
      ∑ r ∈ block Q, F r/n*ch r j := by
    rw [cf,slice,sum_div,sum_mul]
    apply sum_congr rfl
    intro r _
    unfold F ch expo
    split
    · rw [mul_div_right_comm,mul_assoc,←Circle.coe_mul,←AddChar.map_add_eq_mul]
      push_cast
      rw [show -((j:ℝ)*r)/n+j*q/n = ((q:ℝ)-r)*j/n by ring]
    simp
  simp_rw [he]
  rw [sum_comm]
  have hz (r : ℕ) (hr : r ∈ block Q) :
      (∑ j ∈ range n, F r/n*ch r j) = if q=r then F r else 0 := by
    rw [← mul_sum,show ∑ j ∈ range n, ch r j = _ from char_sum ((q:ℤ)-r) hp]
    have hl := (mem_Icc.mp hr).2
    have h : n ∣ ((q:ℤ)-r).natAbs ↔ q=r := by
      constructor
      · intro hh
        have := Nat.eq_zero_of_dvd_of_lt hh (by omega)
        omega
      rintro rfl
      simp
    simp only [h,mul_ite,div_mul_cancel₀ _ (by exact_mod_cast hp.ne' : (n:ℂ) ≠ 0),mul_zero]
  rw [sum_congr rfl hz,sum_ite_eq]
  simp [F,ite_and]

theorem abel_block (hg : SmoothOne g D) (hd : 0 ≤ D) (hq : 0 < Q)
    (hl : 0 < l) (n j : ℕ) :
    ‖expo n j l - 1‖ * ‖slice Q l n j g (block Q)‖ ≤ 14*D := by
  have h₁ := prefix_bound hg hd hq hl (le_refl (5*Q)) n j
  have h₂ := prefix_bound hg hd hq hl (show (Q+1)/2-1 ≤ 5*Q by omega) n j
  rw [show (Q+1)/2-1+1=(Q+1)/2 by omega] at h₂
  have he : slice Q l n j g (block Q) =
      slice Q l n j g (range (5*Q+1)) - slice Q l n j g (range ((Q+1)/2)) := by
    unfold slice block
    rw [← sum_Ico_eq_sub _ (by omega : (Q+1)/2 ≤ 5*Q+1)]
    congr 1
  rw [norm_sub_rev,←norm_mul,he,mul_sub]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

end MX54
