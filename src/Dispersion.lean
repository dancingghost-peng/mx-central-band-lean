import Boundary
import Spectral
import Total19
open Finset
noncomputable section
namespace MX
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Finite Cauchy step. Magnitudes of complex quantities may be used.
The common index is (q,m) at the first step, (r,n,k) at the second. -/
structure Pair where
  I : Finset (ℕ × ℕ × ℕ)
  x : ℕ × ℕ × ℕ → ℝ
  y : ℕ × ℕ × ℕ → ℝ

def Pair.dot (p : Pair) := ∑ i ∈ p.I, p.x i * p.y i
def Pair.norm (p : Pair) := ∑ i ∈ p.I, (p.x i)^2
def Pair.energy (p : Pair) := ∑ i ∈ p.I, (p.y i)^2

theorem Pair.cs (p : Pair) {R : ℝ} (h : p.energy ≤ R) :
    p.dot ≤ Real.sqrt (p.norm * R) := by
  apply Real.le_sqrt_of_sq_le
  apply (sum_mul_sq_le_sq_mul_sq p.I p.x p.y).trans
  exact mul_le_mul_of_nonneg_left h (sum_nonneg fun i _ => sq_nonneg _)

/-- Two unproved unfolding inequalities, with the retained-P branch
given explicitly. The other spectral branches, tails, and exceptional
rows must be paid for in extra2, early terms in extra1. -/
structure Unfolding where
  outer : Pair
  inner : Pair
  factor : ℝ
  nonneg : 0 ≤ factor
  extra1 : ℝ
  extra2 : ℝ
  I : Finset ℕ
  frag : ℕ → MX18.Fragment
  weight : ℕ → ℝ
  positive : ∀ i ∈ I, 0 ≤ weight i
  first : outer.energy ≤ extra1 + factor * inner.dot
  second : inner.energy ≤ extra2 + ∑ i ∈ I, weight i * (frag i).value

def Unfolding.cost (p : Unfolding) :=
  Real.sqrt (p.outer.norm * (p.extra1 + p.factor *
    Real.sqrt (p.inner.norm * (p.extra2 + ∑ i ∈ p.I, p.weight i * (p.frag i).bound))))

theorem Unfolding.estimate (p : Unfolding) : p.outer.dot ≤ p.cost := by
  apply Pair.cs
  apply p.first.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ p.nonneg
  apply Pair.cs
  apply p.second.trans
  apply add_le_add_right
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (p.frag i).value_le (p.positive i hi)

/-- Rows at the endpoint may be paid for by a direct boundary estimate.
For an interior box one must exhibit its actual first Cauchy expansion. -/
inductive Piece (b : Finset Four) (Q : Finset ℕ) (X t : ℕ) : ℝ → Prop
  /-- The two positive squares of draft 19, with the very same sorted
  grid and the original permutation for every modulus band. -/
  | planned {H W : ℕ} {hw : 0 < W} {l : MX19.Labels H}
      (undo : Four → Four) (inj : Function.Injective undo)
      (prod : ∀ x, (undo x).prod = x.prod)
      (rows : b = (l.actual hw).rows.image undo)
      (I : Finset ℕ) (band : ℕ → Finset ℕ)
      (dis : (I : Set ℕ).PairwiseDisjoint band) (cover : I.biUnion band = Q)
      (z : ∀ i, MX19.Plan l hw X (band i))
      (ht : t ≤ H/2) (hx : t < X) (hq : ∀ q ∈ Q, 1 < q ∧ X.Coprime q) :
      Piece b Q X t (∑ i ∈ I, (z i).amount t)
  | boundary (h : t < X) : Piece b Q X t (boundaryCharge b Q X)
  | inner (p : Unfolding) (removed : ℝ)
      (h : ∑ q ∈ Q, |signedRows b X q t| ≤ removed + p.outer.dot) :
      Piece b Q X t (removed + p.cost)

theorem Piece.estimate {b : Finset Four} {Q : Finset ℕ} {X t : ℕ} {r : ℝ}
    (h : Piece b Q X t r) : ∑ q ∈ Q, |signedRows b X q t| ≤ r := by
  cases h with
  | planned undo inj prod rows I band dis cover z ht hx hq =>
    rw [rows]
    apply le_trans _ (MX19.global19 I band dis cover z ht hx hq)
    apply le_of_eq
    apply sum_congr rfl
    intro q _
    rw [project_four]
    unfold signedRows
    rw [sum_image inj.injOn]
    simp only [prod]
  | boundary he => exact boundary_bound b Q he
  | inner p _ he => exact he.trans (add_le_add_right p.estimate _)

/-- Separate obligations for the terms removed in 16. The class does
not prove existence of a decomposition with these costs. -/
structure Removed {H : ℕ} (s : Support H) (X t : ℕ) (Q : Finset ℕ) (C : ℝ) where
  I : Finset ℕ
  terms : ℕ → ℕ → ℝ
  cost : ℕ → ℝ
  split : ∀ q ∈ Q, prefixSum (primeError X q) t - prefixSum (modelError (R4 s) X q) t =
    ∑ i ∈ I, terms i q
  estimate : ∀ i ∈ I, ∑ q ∈ Q, |terms i q| ≤ cost i
  total : ∑ i ∈ I, cost i ≤ C*budget H

structure Partition {H : ℕ} (s : Support H) (X t : ℕ) (Q : Finset ℕ) (C : ℝ) where
  I : Finset ℕ
  b : ℕ → Finset Four
  disjoint : (I : Set ℕ).PairwiseDisjoint b
  cover : I.biUnion b = s.rows
  cost : ℕ → ℝ
  estimates : ∀ i ∈ I, Piece (b i) Q X t (cost i)
  total : ∑ i ∈ I, cost i ≤ C*budget H

theorem assemble {H X : ℕ} {Q : Finset ℕ} {C : ℝ} (s : Support H)
    (early : ∀ t, H/3 ≤ t → t ≤ H/2 → Nonempty (Removed s X t Q C))
    (late : ∀ t, H/3 ≤ t → t ≤ H/2 → Nonempty (Partition s X t Q C)) :
    Estimates H X Q (R4 s) C := by
  constructor
  · intro t ht ht'
    obtain ⟨p⟩ := early t ht ht'
    exact aggregate p.I Q _ p.terms p.cost p.split p.estimate p.total
  · intro t ht ht'
    obtain ⟨p⟩ := late t ht ht'
    exact aggregate p.I Q _ (fun i q => signedRows (p.b i) X q t) p.cost
      (fun q _ => projection_partition s p.I p.b p.disjoint p.cover X q t)
      (fun i hi => (p.estimates i hi).estimate) p.total
end MX
