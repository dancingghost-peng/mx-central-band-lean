import Trace
import Hecke
noncomputable section
open Finset
namespace MX18
set_option autoImplicit false

/-- One dyadic part of the geometric side of the one-index trace.
The variable root will be √a. Keeping gcd instead of √gcd costs τ(a). -/
structure OneBlock (P a : ℕ) (root : ℝ) where
  M : ℕ
  C : Finset ℕ
  pos : 0 < M
  region : ∀ c ∈ C, M ≤ c ∧ c ≤ 2*M ∧ P ∣ c
  G : ℝ
  hG : 0 ≤ G
  term : ℕ → ℝ
  weil : ∀ c ∈ C, term c ≤ (↑(c.gcd a) / (c:ℝ)) * (G * root)

theorem one_trace {P a : ℕ} {root mass diag : ℝ}
    (hp : 0 < P) (ha : 0 < a) (hc : P.Coprime a) (hr : 0 ≤ root)
    (J : Finset ℕ) (B : ℕ → OneBlock P a root)
    (ht : mass ≤ diag + ∑ j ∈ J, ∑ c ∈ (B j).C, (B j).term c) :
    mass ≤ diag + (2 * a.divisors.card / (P:ℝ)) * (∑ j ∈ J, (B j).G) * root := by
  apply ht.trans
  apply add_le_add_right
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro j _
  have hG := (B j).hG
  apply (sum_le_sum (B j).weil).trans
  rw [← sum_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (dyadic_weight (B j).pos hp ha hc (B j).region) (by positivity)

/-- Actual diagonal of dl=d'l' using absolute coefficients. -/
def collisions (rows : Finset (ℕ × ℕ)) (b : ℕ × ℕ → ℝ) : ℝ :=
  ∑ n ∈ rows.image (fun p => p.1*p.2), (∑ p ∈ rows with p.1*p.2 = n, b p)^2

theorem diag_bound (rows : Finset (ℕ × ℕ)) (b : ℕ × ℕ → ℝ)
    (D : ℕ) {L : ℝ} (hl : 0 ≤ L)
    (cap : ∀ p ∈ rows, p.1*p.2 ≠ 0 ∧ (p.1*p.2).divisors.card ≤ D) :
    L * collisions rows b ≤ L * (D * ∑ p ∈ rows, (b p)^2) := by
  apply mul_le_mul_of_nonneg_left _ hl
  apply collision_square rows (fun p => p.1*p.2)
  intro n hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  exact (product_fibre rows (cap p hp).1).trans (cap p hp).2
end MX18
