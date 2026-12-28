import Density72
import Buckets72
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

open MX53 (Room)
open Real
variable {B : ℝ}

def boxes (H i : ℕ) :=
  ((seg H (2*(2:ℝ)^i)) ×ˢ (seg H (H/(2:ℝ)^i))).image (fun p : ℕ × ℕ => p.1*p.2)

def carrier (H t : ℕ) (B : ℝ) :=
  (centralTags H B).biUnion (active55 H t)

theorem boxes_bound (a : Room H) (i : ℕ) :
    ((boxes H i).card:ℝ) ≤ 2*Y^2*H/(logScale H)^2 := by
  unfold boxes
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [card_product,Nat.cast_mul]
  apply (mul_le_mul (density a (by positivity)) (density a (by positivity))
    (by positivity) (by have := a.pos;unfold Y MX53.B;positivity)).trans
  have := a.pos
  apply le_of_eq;field_simp

theorem put_box {u v : ℕ} (hu : 1 < u) (hv : 1 < v)
    (h : u*v ≤ H) (h1 : rough (cut H) u) (h2 : rough (cut H) v)
    (hc : Central H B u) :
    u*v ∈ (buckets H B).biUnion (boxes H) := by
  have hp := Nat.zero_lt_of_lt hu
  have hvp := Nat.zero_lt_of_lt hv
  have hq := Nat.mul_pos hp hvp
  have ux := (Nat.le_of_dvd hq (dvd_mul_right u v)).trans h
  have vx := (Nat.le_of_dvd hq (dvd_mul_left v u)).trans h
  let i := Nat.log 2 u
  have hb : i ∈ buckets H B := mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,ux⟩,hc⟩,rfl⟩
  have lup : u < 2*2^i := by
    rw [←pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
  have vlo : v*2^i ≤ H := (Nat.mul_le_mul_left v (Nat.pow_log_le_self 2 hp.ne')).trans
    (by rw [mul_comm];exact h)
  refine mem_biUnion.mpr ⟨i,hb,mem_image.mpr ⟨(u,v),mem_product.mpr ⟨?_,?_⟩,rfl⟩⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,ux⟩,h1⟩,hu,by exact_mod_cast lup.le⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hvp,vx⟩,h2⟩,hv,
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast vlo)⟩

theorem actual_boxes (a : Room H) (ht : t ≤ H/2) (B : ℝ) :
    (carrier H t B).image Four.prod ⊆ (buckets H B).biUnion (boxes H) := by
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
  obtain ⟨σ,hp⟩ := paired a he
  obtain ⟨hm,_,hu⟩ := mem_filter.mp (MX71.reindex σ hx)
  rw [←preserve σ.symm x]
  obtain ⟨ht',hs'⟩ := both_large hm
  obtain ⟨h1,_⟩ := hp _ hm
  obtain ⟨⟨u,v⟩,k,j⟩ := tile_mem.mp hm
  exact put_box ht' hs' (hu.trans (by omega))
    (MX53.rough_prod (mem_filter.mp k).2.2 (mem_filter.mp j).2.2)
    (MX53.rough_prod (mem_filter.mp u).2.2 (mem_filter.mp v).2.2) h1

theorem box_table (a : Room H) (ht : t ≤ H/2) (B : ℝ) :
    (((carrier H t B).image Four.prod).card:ℝ) ≤
      MX65.bill H (|B|+430)*(2*Y^2*H/(logScale H)^2) := by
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
      MX65.bill H (|B|+430)*(2*Y^2*H/(logScale H)^2)*MX53.B^3 := by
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
end MX72
