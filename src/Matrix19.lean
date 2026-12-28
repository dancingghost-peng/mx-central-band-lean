import Missing19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open Family
variable {level X M : ℕ} {D S : Finset ℕ}

/-- A column of normalized old coefficients before Hecke inversion. -/
def rho (L : ℕ → ℝ) (M : ℕ) (c : ℕ → ℂ) (n : ℕ) :=
  ∑ b ∈ M.divisors, if b ∣ n then c b * (L (n/b):ℂ) else 0

/-- Pair a common kernel with both columns. The right weight here
is conjugated together with the right Fourier coefficient. -/
def contract (D S : Finset ℕ) (X : ℕ) (v w : ℕ → ℂ) (K : ℕ → ℕ → ℂ) :=
  ∑ d ∈ D, ∑ l ∈ S, (v d * star (w l)) * K (X*d) l

def matrix (f : Family level) (M : ℕ) (c : ℕ → ℕ → ℂ) (h : ℕ → ℂ) (m n : ℕ) :=
  ∑ i ∈ f.I, (h i * f.w i) *
    (rho (f.eig i) M (c i) m * star (rho (f.eig i) M (c i) n))

theorem project_old (f : Family level) (M X : ℕ) (D : Finset ℕ) (v : ℕ → ℂ)
    (c : ℕ → ℕ → ℂ) (i : ℕ) :
    f.oldCol M X D v c i = ∑ d ∈ D, v d * rho (f.eig i) M (c i) (X*d) := by
  simp only [oldCol,left,rho,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro b _
  split <;> ring

theorem cut_matrix (f : Family level) (M X : ℕ) (D S : Finset ℕ) (v w : ℕ → ℂ)
    (c : ℕ → ℕ → ℂ) (h : ℕ → ℂ) :
    contract D S X v w (matrix f M c h) =
    ∑ i ∈ f.I, (h i * f.w i) *
      (f.oldCol M X D v c i * star (f.oldCol M 1 S w c i)) := by
  simp only [contract,matrix,mul_sum]
  conv_lhs => enter [2,d]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [project_old,project_old,star_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro d _
  simp only [mul_sum,one_mul,star_mul]
  apply sum_congr rfl
  intro l _
  ring

theorem matrix_le (f : Family level) (M X : ℕ) (D S : Finset ℕ) (v w : ℕ → ℂ)
    (c : ℕ → ℕ → ℂ) (h : ℕ → ℂ) {B : ℝ} (hh : ∀ i ∈ f.I, ‖h i‖ ≤ B) :
    ‖contract D S X v w (matrix f M c h)‖ ≤ B * f.old M X D S v w c := by
  rw [cut_matrix,old,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (f.hw i hi),
    mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh _ hi)
    (mul_nonneg (f.hw i hi) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

def eisMat (u v : ℕ → ℂ) (m n : ℕ) := u m * star (v n)
theorem eis_le (D S : Finset ℕ) (X : ℕ) (v w u z : ℕ → ℂ)
    (A B : ℕ → ℝ) (hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (hu : ∀ d ∈ D, ‖u (X*d)‖ ≤ A d) (hz : ∀ l ∈ S, ‖z l‖ ≤ B l) :
    ‖contract D S X v w (eisMat u z)‖ ≤ (∑ d ∈ D, A d) * ∑ l ∈ S, ‖w l‖ * B l := by
  rw [sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d hd
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l hl
  rw [eisMat,norm_mul,norm_mul,norm_mul,norm_star,norm_star,
    mul_mul_mul_comm, mul_assoc]
  rw [← mul_assoc ‖v d‖]
  exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (hv d hd)).trans (hu _ hd))
    (mul_le_mul_of_nonneg_left (hz _ hl) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans (hu _ hd))
end MX19
