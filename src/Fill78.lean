import Range78
import Rectangle78
import Shadow78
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

def fill (H X : ℕ) (K : ℝ) (i : ℕ) :=
  (Icc (y0 H+1) ⌊cut H⌋₊).filter fun p => p.Prime ∧
    (∃ a ∈ bucket H X K i, a ≤ p) ∧ (∃ b ∈ bucket H X K i, p ≤ b)
def extra (H X : ℕ) (K : ℝ) (i : ℕ) := fill H X K i \ bucket H X K i

theorem subset_fill (H X : ℕ) (K : ℝ) (i : ℕ) : bucket H X K i ⊆ fill H X K i := by
  intro p hp
  obtain ⟨hm,ha,_⟩ := mem_filter.mp (mem_filter.mp hp).1
  exact mem_filter.mpr ⟨hm,ha,⟨p,hp,le_rfl⟩,⟨p,hp,le_rfl⟩⟩

theorem edge_prime (hk : 0<K) (hx : 0<X) (hp : p ∈ extra H X K i) :
    p ∈ X.primeFactors ∧ y0 H < p := by
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  obtain ⟨hm,hp,⟨a,ha,hl⟩,⟨b,hb,hu⟩⟩ := mem_filter.mp hp
  have hh : cell K p = i :=
    le_antisymm ((monotone_cell hk hp.pos hu).trans_eq (mem_filter.mp hb).2)
      ((mem_filter.mp ha).2.symm.trans_le
        (monotone_cell hk (mem_filter.mp (mem_filter.mp ha).1).2.1.pos hl))
  have hf : p ∣ X := by
    by_contra h
    exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hp,hp.coprime_iff_not_dvd.mpr h⟩,hh⟩)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hf,hx.ne'⟩,(mem_Icc.mp hm).1⟩

theorem fill_interval (hi : i ∈ keys H X K) (hk : 2 ≤ K) :
    ∃ a b : ℕ, y0 H < a ∧ a ≤ b ∧ b ≤ 2*a ∧ (b:ℝ) ≤ cut H ∧
      fill H X K i = (Icc a b).filter Nat.Prime := by
  let P := bucket H X K i
  have hn : P.Nonempty := nonempty_bucket hi
  let a := P.min' hn
  let b := P.max' hn
  have ha : a∈P := min'_mem _ _
  have hb : b∈P := max'_mem _ _
  have hl := (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have hu := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hb).1).1).2
  refine ⟨a,b,hl,min'_le P b hb,prime_ratio hk ha hb,
    (Nat.le_floor_iff (by unfold cut;positivity)).mp hu,?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨_,hp,⟨r,hr,h1⟩,⟨s,hs,h2⟩⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(min'_le P r hr).trans h1,h2.trans (le_max' P s hs)⟩,hp⟩
  intro hp
  obtain ⟨hs,hp⟩ := mem_filter.mp hp
  obtain ⟨hm,hr⟩ := mem_Icc.mp hs
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.trans hm,hr.trans hu⟩,hp,⟨a,ha,hm⟩,⟨b,hb,hr⟩⟩

theorem restored_support (hz : z ∈ full H X t e K i) (hp : p ∈ fill H X K i) :
    Labels.lower H < val z*p ∧ val z*p ≤ t := by
  obtain ⟨_,_,⟨a,ha,h1⟩,⟨b,hb,h2⟩⟩ := mem_filter.mp hp
  exact ⟨(box_product hz ha).1.trans_le (Nat.mul_le_mul_left _ h1),
    (Nat.mul_le_mul_left _ h2).trans (box_product hz hb).2⟩
end MX78
