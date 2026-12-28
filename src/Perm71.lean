import Prune71
open Finset Filter
noncomputable section
namespace MX71
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}
open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {u : Bool} {h : ℤ}
open MX19
open MX48 (tile low)
variable {W l a b m : ℕ} {hw : 0 < W} {κ : Key} {x : Four} {t : ℕ}
open MX48 (rough cut)
open MX53 (Room few rough_prod)
open MX54 (high_room tlarge)
open MX55 (fiber_three size short_bound width_le)
open MX50 (width Divs)
variable {Q : Finset ℕ}
open MX48 (moduli bands band oriented Perm undo preserve invert)
open MX55 (active55 tileSum highTile activeTags)

open MX48 (vec)
theorem reindex (σ : Perm) (hx : x ∈ active55 H t e) :
    undo σ.symm x ∈ active55 H t (oriented e σ) := by
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  obtain ⟨⟨hu,hv⟩,hk,hj⟩ := tile_mem.mp hx
  have hr (i : Fin 4) : vec x i ∈ roughAxis H (2^(e i)) (2*2^(e i)) := by
    fin_cases i
    · exact hu
    · exact hj
    · exact hk
    · exact hv
  apply mem_filter.mpr
  refine ⟨tile_mem.mpr ⟨⟨hr (σ.symm 0),hr (σ.symm 3)⟩,hr (σ.symm 2),hr (σ.symm 1)⟩,?_⟩
  rwa [preserve]

theorem rotate (σ : Perm) :
    tileSum H X t q e = tileSum H X t q (oriented e σ) := by
  rw [MX55.raw_tile,MX55.raw_tile]
  apply sum_bij' (fun x _ => undo σ.symm x) (fun x _ => undo σ x)
  · exact fun _ h => reindex σ h
  · intro x h
    have ht := reindex σ.symm h
    have ho : oriented (oriented e σ) σ.symm = e := by
      funext i
      simp [oriented]
    rwa [ho] at ht
  · exact fun x _ => invert σ x
  · exact fun x _ => invert σ.symm x
  · intro x _
    rw [preserve]

def fits (H : ℕ) (e : MX48.Ax) := ∃ σ : Perm, Nonempty (Witness H (oriented e σ))
def Ttags (H : ℕ) := (activeTags H).filter (fits H)
def others (H : ℕ) := (activeTags H).filter fun e => ¬ fits H e
def part (H X t q : ℕ) (E : Finset MX48.Ax) :=
  (-(1:ℂ)/4) * ∑ e ∈ E, highTile H t X q e

theorem partition (H X t q : ℕ) :
    MX55.upperSeven H X t q =
      part H X t q (Ttags H) + part H X t q (others H) := by
  rw [MX55.upperSeven,part,part,←mul_add,Ttags,others,sum_filter_add_sum_filter_not]
end MX71
