import Merge73
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}

open MX72 (carrier)
def table (H X t : ℕ) (B : ℝ) (w : ℕ) := ∑ e ∈ centralTags H B, |D H X t w e|

theorem nt (H X t : ℕ) (B : ℝ) (w : ℕ) : 0 ≤ table H X t B w :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem carrier_le (a : Room H) (ht : t ≤ H/2) (B : ℝ)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    (∑ e ∈ centralTags H B, ∑ x ∈ keep H X t e, g x.prod) ≤
      MX53.B^3 * ∑ n ∈ Icc 1 H, g n := by
  have hz : ((centralTags H B):Set MX48.Ax).PairwiseDisjoint (active55 H t) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hi hj
    exact hij ((MX48.tile_key (mem_filter.mp hi).1).symm.trans (MX48.tile_key (mem_filter.mp hj).1))
  apply le_trans (b:=∑ x ∈ carrier H t B, g x.prod)
  · rw [carrier,sum_biUnion hz]
    exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hg _)
  let U := (carrier H t B).image Four.prod
  have hu : U ⊆ Icc 1 H := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hm,hl,hx⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have := MX53.bp
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hu (fun n _ _ => hg n)) (by positivity : 0 ≤ MX53.B^3))
  rw [←sum_fiberwise_of_maps_to (s:=carrier H t B) (t:=U) (g:=Four.prod)
    (fun x hx => mem_image_of_mem _ hx),mul_sum]
  apply sum_le_sum
  intro n hn
  apply le_trans (b:=∑ _x ∈ (carrier H t B).filter (fun x => x.prod=n), g n)
  · exact le_of_eq (sum_congr rfl fun x h => congrArg g (mem_filter.mp h).2)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (MX72.mult a ht hn) (hg n)

theorem hitprice (hx : H ≤ X) (hX : X < 2*H) (w : ℕ) :
    (∑ n ∈ Icc 1 H, if n%w = X%w then (1:ℝ) else 0) ≤ 2*H/(w:ℝ) + 1 := by
  let U := (Icc 1 H).filter (fun n => n%w=X%w)
  have h : U ⊆ insert X ((MX55.multiples55 (2*H) w).image (fun v => X-v)) := by
    intro n hn
    obtain ⟨hu,he⟩ := mem_filter.mp hn
    have hl := (mem_Icc.mp hu).2
    by_cases h : n = X
    · exact mem_insert.mpr (.inl h)
    apply mem_insert.mpr
    right
    have hw := (Nat.modEq_iff_dvd' (hl.trans hx)).mp (show Nat.ModEq w n X from he)
    exact mem_image.mpr ⟨X-n,MX55.has_multiple (by omega) (by omega) hw,by omega⟩
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply (Nat.cast_le.mpr ((card_le_card h).trans (card_insert_le ..))).trans
  rw [Nat.cast_add,Nat.cast_one]
  apply add_le_add_left
  apply (Nat.cast_le.mpr card_image_le).trans
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using MX55.number (2*H) w
end MX73
