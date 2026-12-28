import Bill78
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

def CoeffWindow (H X t : ℕ) (f : ℕ → ℝ) (P : Finset ℕ) :=
  (∀ m, 0 < m → 0 ≤ f m ∧ f m ≤ MX53.B*MX53.tau m) ∧
  (∀ m ∈ Icc 1 t, f m ≠ 0 → m.Coprime X ∧
    ∀ p ∈ P, Labels.lower H < m*p ∧ m*p ≤ t)

theorem row_unit (hz : z ∈ full H X t e K i) (hi : i ∈ keys H X K) :
    (val z).Coprime X := by
  obtain ⟨p,hp⟩ := nonempty_bucket hi
  have hr := ((mem_filter.mp hz).2 p hp).2.1
  have hj := (mem_product.mp (mem_filter.mp hz).1).1
  have hu : z.1.prod.Coprime X := by
    obtain ⟨x,hx,he⟩ := mem_image.mp hj
    have hc := (mem_filter.mp hx).2
    rw [←proj_eq,he] at hc
    exact (Nat.coprime_mul_iff_left.mp hc).1
  exact Nat.coprime_mul_iff_left.mpr ⟨hu,hr⟩

theorem actual_coeff (h : MX53.Room H) (ht : t ≤ H/2) (hi : i ∈ keys H X K) (e : Ax) :
    CoeffWindow H X t (alpha H X t e K i) (fill H X K i) := by
  refine ⟨fun m hm => ⟨Nat.cast_nonneg _,coeff_bound h ht hm X e K i⟩,?_⟩
  intro m hm ha
  have hh : (items H X t e K i m).Nonempty := by
    by_contra! hg
    simp [alpha,hg] at ha
  obtain ⟨z,hz⟩ := hh
  obtain ⟨hz',rfl⟩ := mem_filter.mp hz
  exact ⟨row_unit hz' hi,fun _ hp => restored_support hz' hp⟩

theorem actual_window (h : MX53.Room H) (ht : t ≤ H/2) (hi : i ∈ keys H X (K78 H))
    (e : Ax) :
    ∃ a b : ℕ, y0 H < a ∧ a ≤ b ∧ b ≤ 2*a ∧ (b:ℝ) ≤ cut H ∧
      CoeffWindow H X t (alpha H X t e (K78 H) i) ((Icc a b).filter Nat.Prime) ∧
      ∀ q, standard H X t q e (K78 H) i =
        ∑ m ∈ Icc 1 t, alpha H X t e (K78 H) i m *
          ∑ p ∈ (Icc a b).filter Nat.Prime, residue X q (m*p) := by
  obtain ⟨a,b,h1,h2,h3,h4,he⟩ := fill_interval hi (grid_size h X).1
  refine ⟨a,b,h1,h2,h3,h4,?_,?_⟩
  · rw [←he]
    exact actual_coeff h ht hi e
  intro q
  rw [standard,he]
end MX78
