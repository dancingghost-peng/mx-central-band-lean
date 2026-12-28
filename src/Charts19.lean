import Total19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open MX
variable {H W X t : ℕ} {Q : Finset ℕ}

/-- Charts undo a fixed permutation per group of boxes. Their sorted
supports can coincide. Only the original ordered records are disjoint. -/
structure Charts (s : Support H) (hw : 0 < W) where
  I : Finset ℕ
  l : ℕ → Labels H
  undo : ℕ → Four → Four
  inj : ∀ i ∈ I, Function.Injective (undo i)
  preserve : ∀ i ∈ I, ∀ x, (undo i x).prod = x.prod
  dis : (I : Set ℕ).PairwiseDisjoint (fun i => ((l i).actual hw).rows.image (undo i))
  cover : I.biUnion (fun i => ((l i).actual hw).rows.image (undo i)) = s.rows

variable {s : Support H} {hw : 0 < W}
theorem Charts.project (a : Charts s hw) (X q t : ℕ) :
    prefixSum (modelError (R4 s) X q) t =
    ∑ i ∈ a.I, prefixSum (modelError (R4 ((a.l i).actual hw)) X q) t := by
  rw [projection_partition s _ _ a.dis a.cover]
  apply sum_congr rfl
  intro i hi
  rw [project_four]
  unfold signedRows
  rw [sum_image (a.inj i hi).injOn]
  simp only [a.preserve i hi]

theorem ordered19 (a : Charts s hw) (I : Finset ℕ) (band : ℕ → Finset ℕ)
    (dis : (I : Set ℕ).PairwiseDisjoint band) (cover : I.biUnion band = Q)
    (z : ∀ i j, Plan (a.l i) hw X (band j))
    (ht : t ≤ H/2) (hx : t < X) (hq : ∀ q ∈ Q, 1 < q ∧ X.Coprime q) :
    ∑ q ∈ Q, |prefixSum (modelError (R4 s) X q) t| ≤
      ∑ i ∈ a.I, ∑ j ∈ I, (z i j).amount t :=
  aggregate a.I Q _ (fun i q => prefixSum (modelError (R4 ((a.l i).actual hw)) X q) t)
    (fun i => ∑ j ∈ I, (z i j).amount t) (fun q _ => a.project X q t)
    (fun i _ => global19 I band dis cover (z i) ht hx hq) le_rfl
end MX19
