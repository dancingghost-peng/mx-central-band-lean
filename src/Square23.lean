import Cut23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

open MX
variable {C : Finset Four} {Q : Finset ℕ}

def amp23 (h : Cover C Q) (p : Test) (q : ℕ) (i : ℤ) :=
  (h.ψ₀ q:ℂ)*((q:ℂ)⁻¹ * 𝓕 p.f (i/(q:ℝ)))
def single23 (h : Cover C Q) (p : Test) (X n q : ℕ) (i : ℤ) :=
  amp23 h p q i * (𝐞 ((i:ℝ)*root X q (n%q)/q):ℂ)
def gate23 (h : Cover C Q) (p : Test) (X R : ℕ) (t : Node) (j : ℕ) (i : ℤ) :=
  ∑ q ∈ h.qs, if admissible R t j q then single23 h p X t.2.1 q i else 0

theorem open_trunc (h : Cover C Q) (p : Test) (X R : ℕ) (t : Node) (J : Finset ℤ) :
    truncated h p X R t J =
    ∑ j ∈ shortAxis C, ∑ i ∈ J.erase 0, gate23 h p X R t j i := by
  rw [truncated,choices,sum_filter,sum_product]
  apply sum_congr rfl
  intro j _
  unfold gate23
  rw [sum_comm (s:=J.erase 0)]
  apply sum_congr rfl
  intro q _
  by_cases hu : admissible R t j q
  · have he : J.erase 0 = J.filter (fun i => i ≠ 0) := by ext; simp [and_comm]
    simp only [hu,if_true,partialHigh,he,sum_filter,mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : i = 0
    · simp [hi]
    · simp only [if_neg hi,if_pos hi,freqTerm,Complex.ofReal_natCast,
        single23,amp23,mul_assoc]
  · simp [hu]

def cross23 (h : Cover C Q) (p : Test) (X R : ℕ) (N : Finset ℕ)
    (W : ℕ → ℝ) (r : ℤ) (k j j' : ℕ) (i i' : ℤ) :=
  ∑ n ∈ N, (W n:ℂ) * (gate23 h p X R (r,n,k) j i *
    star (gate23 h p X R (r,n,k) j' i'))

theorem square23 (h : Cover C Q) (p : Test) (X R : ℕ) (N : Finset ℕ)
    (W : ℕ → ℝ) (r : ℤ) (k : ℕ) (J : Finset ℤ) :
    ((∑ n ∈ N, W n * ‖truncated h p X R (r,n,k) J‖^2 : ℝ):ℂ) =
    ∑ j ∈ shortAxis C, ∑ i ∈ J.erase 0, ∑ j' ∈ shortAxis C, ∑ i' ∈ J.erase 0,
      cross23 h p X R N W r k j j' i i' := by
  have he (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * star z := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,he,open_trunc,star_sum,sum_mul]
  simp only [mul_sum,cross23]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j' _
  rw [sum_comm]
end MX19
