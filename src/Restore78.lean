import Split78
import Span78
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

open MX77 (threeCol)
def panel (H X t q : ℕ) (e : Ax) (f : ℕ → ℝ) :=
  grid (J H X t e) (first H e) (last t e) X q f

theorem original_grid (H X t q : ℕ) (e : Ax) :
    (∑ x ∈ keep H X t e, residue X q x.prod) = panel H X t q e (trueV H X) := by
  rw [←sum_fiberwise_of_maps_to (s:=keep H X t e) (t:=J H X t e) (g:=threeCol)
    (fun x hx => mem_image_of_mem _ hx)]
  apply sum_congr rfl
  intro b hb
  simp only [trueV,ite_mul,one_mul,zero_mul]
  rw [←sum_filter]
  apply sum_bij' (fun x _ => x.v) (fun v _ => put b v)
  · intro x hx
    have he := (mem_filter.mp hx).2
    subst b
    exact mem_filter.mpr ((row_iff hb (v:=x.v)).mp (mem_filter.mp hx).1)
  · intro v hv
    apply mem_filter.mpr
    refine ⟨(row_iff hb).mpr (mem_filter.mp hv),?_⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    rfl
  · intro x hx
    obtain ⟨_,rfl⟩ := mem_filter.mp hx
    rfl
  · intro v _;rfl
  · intro x hx
    rw [←(mem_filter.mp hx).2,proj_eq]

theorem panel_split (hc : (y0 H:ℝ) ≤ cut H) (X t q : ℕ) (e : Ax) :
    panel H X t q e (unit (y0 H) X) = panel H X t q e (trueV H X) +
      panel H X t q e (slice H X) := by
  rw [panel,panel,panel,←grid_plus]
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro v hv
  have hv' := ((span hb).mp hv).1
  rw [classify hc ((mpos hb).trans_le (mem_Ico.mp hv').1)]
end MX78
