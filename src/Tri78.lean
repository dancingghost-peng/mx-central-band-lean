import Open78
import Restore78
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

abbrev Row := Four × ℕ
def val (z : Row) := z.1.prod*z.2
def rows (H X t : ℕ) (e : Ax) := J H X t e ×ˢ Icc 1 t
def eligible (H X t : ℕ) (e : Ax) (z : Row) (p : ℕ) :=
  bound z.2 p ∧ z.2.Coprime X ∧ p*z.2 ∈ interval H t e z.1
def inside (H X t : ℕ) (e : Ax) (z : Row) :=
  (primes H X).filter (eligible H X t e z)
variable {z : Row}
theorem convex {p' : ℕ} (h : eligible H X t e z p)
    (h' : eligible H X t e z p') (hl : p ≤ q) (hu : q ≤ p') :
    eligible H X t e z q := by
  refine ⟨fun i hi => hu.trans (h'.1 i hi),h.2.1,mem_Ioc.mpr ⟨?_,?_⟩⟩
  · exact (mem_Ioc.mp h.2.2).1.trans_le (Nat.mul_le_mul_right _ hl)
  exact (Nat.mul_le_mul_right _ hu).trans (mem_Ioc.mp h'.2.2).2

theorem val_pos (h : z ∈ rows H X t e) : 0 < val z :=
  Nat.mul_pos (bpos (mem_product.mp h).1) (mem_Icc.mp (mem_product.mp h).2).1

theorem support (hz : z ∈ rows H X t e) (hp : p ∈ inside H X t e z) :
    Labels.lower H < val z * p ∧ val z*p ≤ t := by
  have he := ((span (mem_product.mp hz).1).mp (mem_filter.mp hp).2.2.2).2
  rw [val,mul_assoc,mul_comm z.2 p]
  exact he

theorem exchange (H X t q : ℕ) (e : Ax) :
    panel H X t q e (slice H X) =
      ∑ z ∈ rows H X t e, ∑ p ∈ inside H X t e z, residue X q (val z * p) := by
  rw [panel,grid,rows,sum_product]
  apply sum_congr rfl
  intro b hb
  rw [show Ioc (first H e b) (last t e b) = interval H t e b from rfl,
    mark_bij hb (fun v => residue X q (b.prod*v)),pairs,sum_filter,sum_product,sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [inside,sum_filter]
  apply sum_congr rfl
  intro p _
  simp only [val,eligible,mul_assoc,mul_comm p r]
end MX78
