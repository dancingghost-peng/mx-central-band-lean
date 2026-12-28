import W72
import Gap72
import CellB72
open Finset Filter
noncomputable section
namespace MXB72
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}

open MX53 MX54 MX55
variable {e : Ax} {b : ℝ} {t : ℕ}
theorem environments (w : Weil42) (b : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ i, Good H i → ∀ d ∈ bands (moduli H X b), Gap H i d → Context H i d X := by
  have hic : ∀ᶠ H in atTop, Can H := interpolation
  filter_upwards [room53,MX49.small b,hic,MX50.divs,MX54.regular,MX52.tight_eventually,
    MX52A.prep (le_refl MX52.order)] with H a hsm hc hs hr ht hp
  intro X hx hX i hi d hd' hg
  have hm : ∀ q ∈ moduli H X b, Thin H b q := fun _ h => (mem_filter.mp h).2.1
  obtain ⟨f⟩ := MXB72.frame hsm hm (moduli_gt H X b) hi hd' hg
  exact ⟨a,⟨f⟩,hi,hx,hX,hs,hr,ht,hc,w,hp⟩

end MXB72
end

open Finset Filter
noncomputable section
namespace MX72
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}
open MX48 (lab moduli_gt)
open MX53 (Room room53)
open MX71 (cost scaled part)
open MX54 (LS PrimeSW)
open MX56 (outside_turn tile_turn tile_prefix)
variable {Q : Finset ℕ}

theorem B72 (w : Weil42) (ls : LS) (sw0 : MX69.SiegelWalfisz) (b : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X b) → ∀ e ∈ activeTags H, wins H b e →
    (∑ q ∈ band (moduli H X b) d, ‖-(1:ℂ)/4 * highTile H t X q e‖) ≤ cost * size H 18 := by
  filter_upwards [MXB72.environments w b,room53,MX54.exclude (MX69.old_intervals sw0),
    MXB72.uniform,MXB72.tinyDiv,MX50.log_le] with H env a sw hu hs hw'
  intro X t d hx hX ht hd e ha hem
  have hw := hw'.1
  apply promote a sw ht ((filter_subset ..).trans (MX55.small_moduli H X b))
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.2.1)
  · obtain ⟨perm,x,hm,hbox,hf⟩ := hem
    have he' := outside_turn (mem_filter.mp (mem_filter.mp ha).1).2 perm
    let j := Encodable.encode (oriented e perm)
    obtain ⟨hm,hl,hu'⟩ := mem_filter.mp hm
    have hmx : x ∈ tile H (MX48.dims H j) := by
      unfold j
      rw [MX56.fixed_key he']
      exact hm
    have hg : MXB72.Good H j := ⟨x,hmx,hl,hu',hbox⟩
    have sep := gap_of_point a hd hmx hu' hf
    let fn (q : ℕ) := |prefixSum (modelError (R4 ((lab H j).actual hw)) X q) t|
    apply le_trans (b:=∑ q ∈ band (moduli H X b) d, fn q)
    · exact le_of_eq (sum_congr rfl fun q _ => by unfold fn j scaled;rw [tile_turn H X t q e perm,tile_prefix hw he' ht])
    have htp : t < X := by have := a.big;omega
    have cop : ∀ q ∈ band (moduli H X b) d, 1 < q ∧ X.Coprime q := by
      intro q hq
      have h := (mem_filter.mp hq).1
      exact ⟨moduli_gt H X b q h,(mem_filter.mp h).2.2.1⟩
    exact ((MX49.plan H j hw X 400 (moduli_gt H X b) d).bound ht htp cop).trans
      (MXB72.amount_bound ls sw (env X hx hX j hg d hd sep) hs hu hw b ht)

end MX72
