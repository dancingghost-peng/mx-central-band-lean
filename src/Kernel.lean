import Single
open Finset
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1600000

def form (s : Finset ℕ) (c : ℕ → ℝ) (K : ℕ → ℕ → ℝ) :=
  ∑ m ∈ s, ∑ n ∈ s, c m * c n * K m n

def gram (I : Finset ℕ) (w : ℕ → ℝ) (eig : ℕ → ℕ → ℝ) (m n : ℕ) :=
  ∑ i ∈ I, w i * eig i m * eig i n

theorem gram_eq (s I : Finset ℕ) (c w : ℕ → ℝ) (eig : ℕ → ℕ → ℝ) :
    ∑ i ∈ I, w i * (∑ m ∈ s, c m * eig i m)^2 = form s c (gram I w eig) := by
  unfold form gram
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro i _
  ring

/-- Pointwise trace equality for the same basis and all positive indices.
The residual represents the unused part of a positive spectral measure.
Its positivity is a quadratic assertion, never entrywise positivity. -/
structure TraceIdentity (I : Finset ℕ) (w : ℕ → ℝ) (eig : ℕ → ℕ → ℝ)
    (L : ℝ) (K : ℕ → ℕ → ℝ) where
  rest : ℕ → ℕ → ℝ
  trace : ∀ m n, 0 < m → 0 < n →
    gram I w eig m n + rest m n = (if m = n then L else 0) + K m n
  positive : ∀ s : Finset ℕ, (∀ n ∈ s, 0 < n) → ∀ c, 0 ≤ form s c rest

variable {I : Finset ℕ} {w : ℕ → ℝ} {eig : ℕ → ℕ → ℝ} {L : ℝ} {K : ℕ → ℕ → ℝ}

theorem TraceIdentity.apply_form (h : TraceIdentity I w eig L K)
    (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) (c : ℕ → ℝ) :
    ∑ i ∈ I, w i * (∑ n ∈ s, c n * eig i n)^2 ≤
      L * (∑ n ∈ s, (c n)^2) + form s c K := by
  rw [gram_eq]
  apply (le_add_of_nonneg_right (h.positive s hs c)).trans
  unfold form
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  rw [← sum_add_distrib]
  have eq : ∑ n ∈ s, c m * c n * (if m = n then L else 0) = L*(c m)^2 := by
    rw [sum_eq_single_of_mem m hm]
    · simp only [if_true]; ring
    · intro n _ hn
      simp [Ne.symm hn]
  rw [← eq, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  rw [← mul_add, ← mul_add, h.trace m n (hs m hm) (hs n hn)]

theorem TraceIdentity.point (h : TraceIdentity I w eig L K) {a : ℕ} (ha : 0 < a) :
    ∑ i ∈ I, w i * (eig i a)^2 ≤ L + K a a := by
  simpa [form] using h.apply_form {a} (by simpa using ha) (fun _ => 1)

abbrev Row := ℕ × ℕ
def index (p : Row) := p.1*p.2
def column (rows : Finset Row) (b : Row → ℝ) (m : ℕ) :=
  ∑ p ∈ rows with index p = m, b p

/-- Push forward along the product, or sum over the uncontracted factors.
This identity still holds when multiple ordered rows have the same product. -/
theorem project_linear (rows : Finset Row) (b : Row → ℝ) (f : ℕ → ℝ) :
    ∑ m ∈ rows.image index, column rows b m * f m =
      ∑ p ∈ rows, b p * f (index p) := by
  rw [← sum_fiberwise_of_maps_to (s:=rows) (t:=rows.image index)
    (fun p hp => mem_image_of_mem index hp) (fun p => b p * f (index p))]
  apply sum_congr rfl
  intro m _
  unfold column
  rw [sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]

def two_rows (rows : Finset Row) (b : Row → ℝ) (K : ℕ → ℕ → ℝ) (d e : ℕ) :=
  ∑ p ∈ rows with p.1 = d, ∑ q ∈ rows with q.1 = e, b p * b q * K (index p) (index q)

theorem project_kernel (rows : Finset Row) (S : Finset ℕ) (b : Row → ℝ)
    (h : ∀ p ∈ rows, p.1 ∈ S) (K : ℕ → ℕ → ℝ) :
    form (rows.image index) (column rows b) K = ∑ d ∈ S, ∑ e ∈ S, two_rows rows b K d e := by
  have eq (m : ℕ) := project_linear rows b (K m)
  have eq' := project_linear rows b (fun m => ∑ q ∈ rows, b q * K m (index q))
  unfold form two_rows
  simp only [mul_assoc, ← mul_sum]
  simp_rw [eq]
  rw [eq']
  symm
  rw [← sum_fiberwise_of_maps_to (s:=rows) (t:=S) (g:=Prod.fst) h
    (fun p => b p * ∑ q ∈ rows, b q * K (index p) (index q))]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← mul_sum]
  congr 1
  exact sum_fiberwise_of_maps_to (g:=Prod.fst) h (fun q => b q * K (index p) (index q))
end MX18
