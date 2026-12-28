import Budget19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open MX
open scoped Classical
variable {X H W t : ℕ} {Q : Finset ℕ}

def eligible (X : ℕ) (x : Four) := (times (inn x)).Coprime X ∧ Squarefree x.j
def Grid.prune (g : Grid) (X : ℕ) : Grid where
  all := g.all.filter (eligible X)
  labels := g.labels
  base := g.base
  label := g.label
  W := g.W
  hw := g.hw
  member := fun _ h => g.member _ (mem_filter.mp h).1
  span := fun _ h => g.span _ (mem_filter.mp h).1

theorem Grid.label_prune {g : Grid} (h : Labelled g) (X : ℕ) : Labelled (g.prune X) := by
  intro x hx y hy he
  obtain ⟨ha,_⟩ := mem_filter.mp hx
  obtain ⟨hb,hy'⟩ := mem_filter.mp hy
  obtain ⟨hc,hd⟩ := h x ha y hb he
  exact ⟨mem_filter.mpr ⟨hc,hy'⟩,hd⟩

def Grid.removed (g : Grid) (X lo t : ℕ) := (g.active lo t).filter fun x => ¬eligible X x

theorem Grid.prune_eq (g : Grid) (X lo t q : ℕ) :
    signedRows (g.active lo t) X q t =
    signedRows ((g.prune X).active lo t) X q t + signedRows (g.removed X lo t) X q t := by
  have he : (g.prune X).active lo t = (g.active lo t).filter (eligible X) := by
    ext x
    simp only [active,prune,mem_filter]
    tauto
  rw [he,removed,signedRows,signedRows,signedRows,sum_filter_add_sum_filter_not]

def Grid.charge (g : Grid) (X lo t : ℕ) (c : ∀ k, Cover (g.cell k) Q)
    (p : Key → Test) (R : Key → ℕ) :=
  ∑ k ∈ g.good lo t, (Q.card:ℝ)*beta2 (g.cell k)*rawCharge (c k) (p k) X (R k)/16

theorem Grid.charge_bound (g : Grid) (X lo t : ℕ) (c : ∀ k, Cover (g.cell k) Q)
    (p : Key → Test) (R : Key → ℕ) (hp : ∀ k, Smooth (c k) (p k))
    (hq : ∀ q ∈ Q, 1 < q ∧ X.Coprime q) :
    (∑ k ∈ g.good lo t, (g.bill c X k)^2) ≤ g.charge X lo t c p R := by
  apply sum_le_sum
  intro k _
  have hd : 0 ≤ dispersion (c k) X :=
    (sum_nonneg (fun _ _ => sq_nonneg _)).trans (enlarge (c k) hq)
  have hb : 0 ≤ beta2 (g.cell k) := sum_nonneg fun _ _ => sq_nonneg _
  have h := charge_le (c k) (p k) X (R k) (hp k)
  rw [← poisson_first _ _ (hp k),Complex.ofReal_re] at h
  rw [Grid.bill,mul_pow,Real.sq_sqrt (by positivity)]
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Q.card:ℝ)*beta2 (g.cell k)))
      (by norm_num : (0:ℝ) ≤ 16))
  exact le_of_eq (by ring)

def Grid.amount (g : Grid) (X lo t : ℕ) (c : ∀ k, Cover (g.cell k) Q)
    (p : Key → Test) (R : Key → ℕ) :=
  Real.sqrt ((g.labels.card:ℝ)*(2*g.W)^4 * g.charge X lo t c p R) + g.endpoint Q X t

theorem pruned_prefix (l : Labels H) (hw : 0 < W)
    (ht : t ≤ H/2) (hx : t < X) (hq : ∀ q ∈ Q, 1 < q ∧ X.Coprime q)
    (c : ∀ k, Cover (((l.grid hw).prune X).cell k) Q) (p : Key → Test)
    (hp : ∀ k, Smooth (c k) (p k)) (R : Key → ℕ) :
    ∑ q ∈ Q, |prefixSum (modelError (R4 (l.actual hw)) X q) t| ≤
      ((l.grid hw).prune X).amount X (Labels.lower H) t c p R +
      boundaryCharge ((l.grid hw).removed X (Labels.lower H) t) Q X := by
  let g := l.grid hw
  let G := g.prune X
  let lo := Labels.lower H
  let s : Support H := ⟨G.active lo (H/2),fun x h =>
    (l.actual hw).valid x (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)⟩
  calc
    _ ≤ ∑ q ∈ Q, (|prefixSum (modelError (R4 s) X q) t| +
          |signedRows (g.removed X lo t) X q t|) := by
      apply sum_le_sum
      intro q _
      rw [g.prefix_active (l.actual hw) (lo:=lo) rfl ht,G.prefix_active s (lo:=lo) rfl ht,
        g.prune_eq]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply add_le_add _ (boundary_bound _ _ hx)
      apply (G.prefix_charge s (lo:=lo) rfl (Grid.label_prune (l.labelled hw) X) ht hx hq c).trans
      exact add_le_add_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (G.charge_bound X lo t c p R hp hq) (by positivity))) _
end MX19
