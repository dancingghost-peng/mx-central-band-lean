import Sieve26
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

structure Forms (q : ℕ) where
  I : Finset ℕ
  a : ℕ → ℂ
  eig : ℕ → ℕ → ℝ
  hecke : ∀ i ∈ I, Forward q (eig i)
variable {q X : ℕ} {T K η : ℝ}
def Forms.family (f : Forms q) : Family q :=
  ⟨f.I, fun i => ‖f.a i‖^2, f.eig,fun _ _ => by positivity,f.hecke⟩

/-- D is the normalized coefficient in (4.23) or (4.24), including
the square root of the positive spectral measure. -/
structure Drappeau (f : Forms q) (T K η : ℝ) where
  basis : Finset ℕ
  D : ℕ → ℕ → ℂ
  sub : f.I ⊆ basis
  scale : ℕ → ℂ
  norm : ∀ i ∈ f.I, ‖scale i‖^2 ≤ 2
  coeff : ∀ i ∈ f.I, ∀ n, 0 < n → f.a i * (f.eig i n:ℂ) = scale i * D i n
  ht : 1 ≤ T
  hk : 0 ≤ K
  he : 0 ≤ η
  prop47 : ∀ (s : Finset ℕ) (v : ℕ → ℂ) (N : ℝ), 1/2 ≤ N →
    (∀ n ∈ s, N < n ∧ (n:ℝ) ≤ 2*N) →
    ∑ i ∈ basis, ‖∑ n ∈ s, v n * D i n‖^2 ≤
      K*((4*T)^2 + N^(1+η)/q)*∑ n ∈ s, ‖v n‖^2

variable {f : Forms q} (a : Drappeau f T K η)
theorem Drappeau.restrict (s : Finset ℕ) (v : ℕ → ℂ) (ps : ∀ n ∈ s, 0 < n) :
    ∑ i ∈ f.family.I, f.family.w i * ‖col s v (f.family.eig i)‖^2 ≤
      2*∑ i ∈ a.basis, ‖∑ n ∈ s, v n * a.D i n‖^2 := by
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg a.sub (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro i hi
  have eq : f.a i * col s v (f.eig i) = a.scale i * ∑ n ∈ s, v n*a.D i n := by
    rw [col,mul_sum,mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [mul_left_comm,a.coeff i hi n (ps n hn),mul_left_comm]
  change ‖f.a i‖^2 * ‖col s v (f.eig i)‖^2 ≤ _
  rw [← mul_pow,← norm_mul,eq,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (a.norm i hi) (by positivity)

end Spec

end Estimate
end MX19
