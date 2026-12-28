import Position77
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

open MX72 (pass)
open MX76 (cnt sixteenth cubeless residual taxCost tax bad damage weighted_square)
variable {S : Finset Four}
def pool (H X t : ℕ) (B : ℝ) := (centralTags H B).biUnion (keep H X t)
def good (H X t : ℕ) (B : ℝ) (P : Finset ℕ) :=
  (pool H X t B).filter fun x => pass P (X-x.prod)

theorem pool_mem (h : x ∈ pool H X t B) :
    x ∈ carrier H t B ∧ x.prod ≤ t ∧ x.prod.Coprime X := by
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp h
  exact ⟨mem_biUnion.mpr ⟨e,he,(mem_filter.mp hx).1⟩,(MX74.support hx).2,(mem_filter.mp hx).2⟩

theorem pool_sum (H X t : ℕ) (B : ℝ) (f : Four → ℝ) :
    ∑ x ∈ pool H X t B, f x = ∑ e ∈ centralTags H B, ∑ x ∈ keep H X t e, f x := by
  apply sum_biUnion
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro x hi hj
  exact hij ((MX48.tile_key (MX74.tile_of hi)).symm.trans (MX48.tile_key (MX74.tile_of hj)))

theorem good_card (H X t : ℕ) (B : ℝ) (P : Finset ℕ) :
    ((good H X t B P).card:ℝ) = positions H X t B P := by
  unfold positions
  rw [←pool_sum,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem pool_cost (a : MX53.Room H) (ht : t ≤ H/2) (hx : t < X)
    (hs : S ⊆ pool H X t B) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ x ∈ S, f (X-x.prod) ≤ MX53.B^3 * ∑ m ∈ Icc 1 X, f m := by
  have hn (x : Four) (h : x ∈ S) := (pool_mem (hs h)).2.1
  have hm (x : Four) (h : x ∈ S) : X-x.prod ∈ Icc 1 X := by
    have := hn x h
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  rw [←sum_fiberwise_of_maps_to hm,mul_sum]
  apply sum_le_sum
  intro m _
  let A := S.filter fun x => X-x.prod=m
  by_cases h : A.Nonempty
  · obtain ⟨x,h⟩ := h
    have hv := (pool_mem (hs (mem_filter.mp h).1)).1
    have hu : A ⊆ (carrier H t B).filter (fun y => y.prod=x.prod) := by
      intro y hy
      obtain ⟨hy',he⟩ := mem_filter.mp hy
      obtain ⟨hx',he'⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(pool_mem (hs hy')).1,by have := hn x hx';have := hn y hy';omega⟩
    have hb := (Nat.cast_le.mpr (card_le_card hu)).trans
      (mult a ht (mem_image_of_mem _ hv))
    apply le_trans _ (mul_le_mul_of_nonneg_right hb (hf m))
    rw [←nsmul_eq_mul,←sum_const]
    exact le_of_eq (sum_congr rfl fun _ hy => congrArg f (mem_filter.mp hy).2)
  change (∑ x ∈ A, _) ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  have := MX53.bp
  exact mul_nonneg (by positivity) (hf m)

theorem pool_moment (a : MX53.Room H) (ht : t ≤ H/2) (hx : t < X)
    (hs : S ⊆ pool H X t B) (hy : 1 < Y) :
    ∑ x ∈ S, cnt Y (X-x.prod)^16 ≤ MX53.B^3 * (X*(exp 4 * (1+log Y)) ^ 65535) := by
  exact (pool_cost a ht hx hs (fun i => cnt Y i^16) (fun _ => by positivity)).trans
    (mul_le_mul_of_nonneg_left (sixteenth hy X) (by have := MX53.bp;positivity))

theorem pool_bound (a : MX53.Room H) (ht : t ≤ H/2) (X : ℕ) (B : ℝ) :
    ((pool H X t B).card:ℝ) ≤ MX72.C0 H B := by
  have he := pool_sum H X t B (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [he]
  apply le_trans _ (central_mass a ht B)
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr (card_filter_le ..)

theorem all_tax (h : MX53.Room H) (ht : t ≤ H/2) (hy : 1 < Y) (hz : 0 < Z)
    (hu : u ≤ (Z+1)^r) (hq : Q ⊆ Icc l u)
    (ha : ∀ q ∈ Q, residual Y Z q) (hc : ∀ q ∈ Q, cubeless q)
    (hl : ∀ q ∈ Q, logScale H/4 ≤ log q)
    (hj : 1 < z) (hi : 1 ≤ log z) (hm : log H ≤ z) (hp : 0 < l)
    (hb : u ≤ H) (X : ℕ) (B : ℝ) :
    ((pool H X t B).card:ℝ) * (∑ q ∈ Q, 1/(q.totient:ℝ)) ≤ taxCost H l u Y r z B := by
  have h0 := pool_bound h ht X B
  have he : Q ⊆ Icc 1 u := hq.trans (Icc_subset_Icc_left hp)
  apply mul_le_mul h0 _ (by positivity) ((Nat.cast_nonneg _).trans h0)
  apply (tax hj hi hm hp hb hq).trans
  have : 0 ≤ log z := by linarith
  exact mul_le_mul_of_nonneg_right (MX76.leftover h hy hz hu he ha hc hl)
    (by unfold MX75.budgetPhi;positivity)

theorem bad_pool (a : MX53.Room H) (ht : t ≤ H/2) (hx : t < X)
    (hy : 0 < Y) (hu : 1 < X) (B : ℝ) :
    (∑ x ∈ pool H X t B, if bad Y (X-x.prod) then MX53.tau (X-x.prod) else 0) ≤
      damage Y X := by
  apply (pool_cost a ht hx (Subset.refl (pool H X t B))
    (fun i => if bad Y i then MX53.tau i else 0) (fun i => by
      split
      · exact MX53.tn i
      exact le_rfl)).trans
  rw [←sum_filter]
  have := MX53.bp
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
    (Real.sqrt_le_sqrt (weighted_square hy hu)))


end MX77
