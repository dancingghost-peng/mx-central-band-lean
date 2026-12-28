import Split77
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

open MX72 (boxes boxes_bound put_box buckets count_buckets)
open MX53 (Room)
open MX48 (preserve)
def carrier (H t : ℕ) (B : ℝ) := (centralTags H B).biUnion (active55 H t)
theorem actual_boxes (a : Room H) (ht : t ≤ H/2) (B : ℝ) :
    (carrier H t B).image Four.prod ⊆ (buckets H B).biUnion (boxes H) := by
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
  obtain ⟨σ,hp⟩ := (mem_filter.mp he).2
  obtain ⟨hm,_,hu⟩ := mem_filter.mp (MX71.reindex σ hx)
  rw [←preserve σ.symm x]
  obtain ⟨ht',hs'⟩ := large hm
  obtain ⟨h1,_⟩ := hp _ hm
  obtain ⟨hr,hs⟩ := divisors hm
  rw [prod_eq] at hu ⊢
  exact put_box ht' hs' (hu.trans (by omega)) hr hs h1

theorem box_table (a : Room H) (ht : t ≤ H/2) (B : ℝ) :
    (((carrier H t B).image Four.prod).card:ℝ) ≤
      MX65.bill H (|B|+430)*(2*MX72.Y^2*H/(logScale H)^2) := by
  apply (Nat.cast_le.mpr (card_le_card (actual_boxes a ht B))).trans
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (s:=buckets H B) (fun i _ => boxes_bound a i)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (count_buckets a B) (by positivity)

theorem mult (a : Room H) (ht : t ≤ H/2)
    (hn : n ∈ (carrier H t B).image Four.prod) :
    (((carrier H t B).filter (fun x => x.prod=n)).card:ℝ) ≤ MX53.B^3 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hm,_,hu⟩ := mem_filter.mp hx
  obtain ⟨hp,hr⟩ := MX71.axes hm
  have h3 := (show x.prod ≤ H by omega).trans (Nat.le_self_pow (by decide : 3 ≠ 0) H)
  have h := MX53.few (by exact_mod_cast (show 1 < H from a.big)) hp h3 hr
  apply (Nat.cast_le.mpr (MX55.fiber_three _ hp)).trans
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) h _

theorem central_mass (a : Room H) (ht : t ≤ H/2) (B : ℝ) :
    (∑ e ∈ centralTags H B, ((active55 H t e).card:ℝ)) ≤
      MX65.bill H (|B|+430)*(2*MX72.Y^2*H/(logScale H)^2)*MX53.B^3 := by
  have hz : ((centralTags H B):Set MX48.Ax).PairwiseDisjoint (active55 H t) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hi hj
    exact hij ((MX48.tile_key (mem_filter.mp hi).1).symm.trans (MX48.tile_key (mem_filter.mp hj).1))
  rw [←Nat.cast_sum,←card_biUnion hz]
  change ((carrier H t B).card:ℝ) ≤ _
  have h := sum_fiberwise_of_maps_to (s:=carrier H t B) (t:=(carrier H t B).image Four.prod)
    (g:=Four.prod) (fun _ h => mem_image_of_mem _ h) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [←h]
  apply (sum_le_sum fun n hn => mult a ht hn).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (box_table a ht B) (by have := MX53.bp; positivity)

end MX77
