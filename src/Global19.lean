import Dispersion19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000

open MX
namespace Grid
variable {H t X lo : ℕ} {Q : Finset ℕ} (g : Grid)
def bill (c : ∀ k, Cover (g.cell k) Q) (X : ℕ) (k : Key) :=
  (1:ℝ)/4 * Real.sqrt (Q.card * beta2 (g.cell k) * dispersion (c k) X)
def total (c : ∀ k, Cover (g.cell k) Q) (X lo t : ℕ) :=
  (∑ k ∈ g.good lo t, g.bill c X k) + g.endpoint Q X t

theorem prefix_active (s : Support H) (hs : s.rows = g.active lo (H/2)) (ht : t ≤ H/2)
    (X q : ℕ) :
    prefixSum (modelError (R4 s) X q) t = signedRows (g.active lo t) X q t := by
  rw [project_four,hs]
  simp only [signedRows,active,sum_filter]
  apply sum_congr rfl
  intro x _
  split_ifs <;> first | rfl | omega

theorem from_cells (s : Support H) (hs : s.rows = g.active lo (H/2))
    (h : Labelled g) (ht : t ≤ H/2) (hx : t < X)
    (hq : ∀ q ∈ Q, 1 < q ∧ X.Coprime q) (c : ∀ k, Cover (g.cell k) Q) :
    ∑ q ∈ Q, |prefixSum (modelError (R4 s) X q) t| ≤ g.total c X lo t := by
  have hi (k : Key) (hk : k ∈ g.good lo t) :
      ∑ q ∈ Q, |signedRows (g.cell k) X q t| ≤ g.bill c X k := by
    have hcell (x : Four) (he : x ∈ g.cell k) : 1 ≤ x.prod ∧ x.prod ≤ t := by
      have hv := (mem_filter.mp hk).2 x he
      omega
    apply (first_square (rect_cell h k) hcell X Q).trans
    have hb : 0 ≤ beta2 (g.cell k) := sum_nonneg fun _ _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (enlarge (c k) hq) (by positivity))) (by norm_num)
  calc
    _ ≤ ∑ q ∈ Q, ((∑ k ∈ g.good lo t, |signedRows (g.cell k) X q t|) +
        |signedRows (g.fringe lo t) X q t|) := by
      apply sum_le_sum
      intro q _
      rw [g.prefix_active s hs ht,g.split]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_sum_le_sum_abs _ _) _)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_comm]
      exact add_le_add (sum_le_sum hi) (g.endpoint_le Q lo hx)

/-- The total does not require a list of costs or a bound on its sum. -/
theorem count_cost (c : ∀ k, Cover (g.cell k) Q) (X lo t : ℕ) :
    g.total c X lo t ≤ Real.sqrt ((g.labels.card:ℝ)*(2*g.W)^4 *
      ∑ k ∈ g.good lo t, (g.bill c X k)^2) + g.endpoint Q X t := by
  apply add_le_add_left
  have hl : ((g.good lo t).card:ℝ) ≤ (g.labels.card:ℝ)*(2*g.W)^4 := by
    exact_mod_cast (card_le_card (filter_subset _ _)).trans g.count
  apply Real.le_sqrt_of_sq_le
  have he := sum_mul_sq_le_sq_mul_sq (g.good lo t) (fun _ => (1:ℝ)) (g.bill c X)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  exact he.trans (mul_le_mul_of_nonneg_right hl (sum_nonneg fun _ _ => sq_nonneg _))

theorem prefix_charge (s : Support H) (hs : s.rows = g.active lo (H/2))
    (h : Labelled g) (ht : t ≤ H/2) (hx : t < X)
    (hq : ∀ q ∈ Q, 1 < q ∧ X.Coprime q) (c : ∀ k, Cover (g.cell k) Q) :
    ∑ q ∈ Q, |prefixSum (modelError (R4 s) X q) t| ≤
    Real.sqrt ((g.labels.card:ℝ)*(2*g.W)^4 *
      ∑ k ∈ g.good lo t, (g.bill c X k)^2) + g.endpoint Q X t :=
  (g.from_cells s hs h ht hx hq c).trans (g.count_cost c X lo t)
end Grid
end MX19
