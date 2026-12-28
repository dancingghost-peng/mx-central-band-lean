import Edge78
open Finset Filter
noncomputable section
namespace MX78
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
variable {H d X M N k j D p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX77 (m0 n0 J bigAt colsAt freeCost y0 d0 breadth admissible)
open MX48 (cut rough)
variable {A : Finset Four} {a b : Four}
variable {K : ℝ} {z : Row} {i : ℕ}

def keys (H X : ℕ) (K : ℝ) := (primes H X).image (cell K)
def full (H X t : ℕ) (e : Ax) (K : ℝ) (i : ℕ) :=
  (rows H X t e).filter fun z => complete H X t e z K i
def flat (H X t q : ℕ) (e : Ax) (K : ℝ) :=
  ∑ i ∈ keys H X K, ∑ z ∈ full H X t e K i,
    ∑ p ∈ bucket H X K i, residue X q (val z * p)
theorem full_inside (hz : z ∈ full H X t e K i) (hp : p ∈ bucket H X K i) :
    p ∈ inside H X t e z :=
  mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hz).2 p hp⟩

theorem box_product (hz : z ∈ full H X t e K i) (hp : p ∈ bucket H X K i) :
    Labels.lower H < val z*p ∧ val z*p ≤ t :=
  support (mem_filter.mp hz).1 (full_inside hz hp)

theorem decomp (z : Row) (K : ℝ) (H X t : ℕ) (e : Ax) (f : ℕ → ℝ) :
    (∑ p ∈ inside H X t e z, f p) =
    (∑ i ∈ keys H X K, if complete H X t e z K i then
      ∑ p ∈ bucket H X K i, f p else 0) + ∑ p ∈ edge H X t e z K, f p := by
  let C := complete H X t e z K
  let I := inside H X t e z
  let P := I.filter (fun p => C (cell K p))
  have h := sum_filter_add_sum_filter_not I (fun p => C (cell K p)) f
  apply Eq.trans h.symm
  congr 1
  have ht : ∀ p ∈ P, cell K p ∈ keys H X K :=
    fun _ hp => mem_image_of_mem _ (mem_filter.mp (mem_filter.mp hp).1).1
  rw [←sum_fiberwise_of_maps_to ht]
  apply sum_congr rfl
  intro j _
  by_cases hj : C j
  · rw [if_pos hj]
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    constructor
    · intro hp
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1,
        (mem_filter.mp hp).2⟩
    intro hp
    have he := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hp).1,hj p hp⟩,
      by change C (cell K p);rwa [he]⟩,he⟩
  rw [if_neg hj]
  apply sum_eq_zero
  intro p hp
  obtain ⟨hh,he⟩ := mem_filter.mp hp
  have hm : C (cell K p) := (mem_filter.mp hh).2
  exact (hj (he ▸ hm)).elim

theorem partition_cells (H X t q : ℕ) (e : Ax) (K : ℝ) :
    panel H X t q e (slice H X) = flat H X t q e K +
      ∑ z ∈ rows H X t e, ∑ p ∈ edge H X t e z K, residue X q (val z*p) := by
  rw [exchange]
  simp_rw [decomp (K:=K) (H:=H) (X:=X) (t:=t) (e:=e)]
  rw [sum_add_distrib]
  congr 1
  rw [sum_comm,flat]
  apply sum_congr rfl
  intro i _
  rw [full,sum_filter]
end MX78
