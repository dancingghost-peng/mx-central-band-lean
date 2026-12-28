import Old26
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

variable {q R M : ℕ}
def fourier (f : Forms q) (R M : ℕ) (xi : ℕ → ℕ → ℂ) (i n : ℕ) :=
  f.a i * ∑ b ∈ M.divisors, if b ∣ n then
    ((Real.sqrt (ratio q R)*b/Real.sqrt M:ℝ):ℂ) * xi i b * (f.eig i (n/b):ℂ) else 0
def block (f : Forms q) (R M : ℕ) (xi : ℕ → ℕ → ℂ) (h : ℕ → ℂ) (m n : ℕ) :=
  ∑ i ∈ f.I, h i * (fourier f R M xi i m * star (fourier f R M xi i n))
theorem block_eq (f : Forms q) (xi : ℕ → ℕ → ℂ) (h : ℕ → ℂ) :
    block f R M xi h = matrix f.family M (oldCoeff q R M xi) h := by
  funext m n
  rw [block,matrix]
  apply sum_congr rfl
  intro i _
  change h i * (f.a i * rho (f.eig i) M (oldCoeff q R M xi i) m * star (f.a i * rho (f.eig i) M (oldCoeff q R M xi i) n)) =
    h i * ((‖f.a i‖^2:ℝ):ℂ) * _
  simp only [Forms.family,star_mul',Complex.star_def,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  ring

end Spec

end Estimate
end MX19
