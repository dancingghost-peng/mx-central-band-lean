import Edge78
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

theorem small_bucket (hk : 0<K) (hy : K ≤ y0 H) (ht : t ≤ H) (hz : z ∈ rows H X t e)
    (hs : P ⊆ inside H X t e z) (he : ∀ p ∈ P, cell K p = i) :
    (P.card:ℝ) * K * val z ≤ 2*H := by
  rcases P.eq_empty_or_nonempty with rfl|hp
  · simp
  let a := P.min' hp
  let b := P.max' hp
  have ha : a ∈ P := min'_mem _ _
  have hb : b ∈ P := max'_mem _ _
  have hu : P ⊆ Icc a b := fun p h => mem_Icc.mpr ⟨min'_le _ _ h,le_max' _ _ h⟩
  have hm : a ≤ b := min'_le _ _ hb
  have hc : (P.card:ℝ) ≤ (b:ℝ)+1-a := by
    have hh := card_le_card hu
    rw [Nat.card_Icc] at hh
    have := Nat.cast_le (α:=ℝ) |>.mpr hh
    rwa [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at this
  have hp' (p : ℕ) (h : p ∈ P) : 0<p := (mem_filter.mp (mem_filter.mp (hs h)).1).2.1.pos
  have h1 := spread hk (hp' a ha) (hp' b hb) ((he a ha).trans (he b hb).symm)
  have h2 : K ≤ b := hy.trans (Nat.cast_le.mpr
    (show y0 H ≤ b by have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (hs hb)).1).1).1;omega))
  have hd : (P.card:ℝ)*K ≤ 2*b := by linarith [mul_le_mul_of_nonneg_left hc hk.le]
  have h3 : (val z:ℝ)*b ≤ H := by exact_mod_cast (support hz (hs hb)).2.trans ht
  linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) (val z))]

theorem small_edge (hk : 0<K) (hy : K ≤ y0 H) (ht : t ≤ H) (hz : z ∈ rows H X t e) :
    ((edge H X t e z K).card:ℝ)*K * val z ≤ 4*H := by
  let I := inside H X t e z
  let F := fun i => I.filter (fun p => cell K p = i)
  have hprice (i : ℕ) := small_bucket (i:=i) hk hy ht hz
    (P:=F i) (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  rcases I.eq_empty_or_nonempty with he|hn
  · have h : edge H X t e z K = ∅ := by
      unfold edge
      rw [show inside H X t e z = ∅ from he,filter_empty]
    simp [h]
  let a := cell K (I.min' hn)
  let b := cell K (I.max' hn)
  have hs : edge H X t e z K ⊆ F a ∪ F b := by
    intro p hp
    have hi := (mem_filter.mp hp).1
    exact mem_union.mpr ((ends hk hp hn).imp (fun h => mem_filter.mpr ⟨hi,h⟩)
      (fun h => mem_filter.mpr ⟨hi,h⟩))
  have hc : ((edge H X t e z K).card:ℝ) ≤ (F a).card + ((F b).card:ℝ) :=
    by exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hk.le)
    (Nat.cast_nonneg _)).trans
  linarith [hprice a,hprice b]
end MX78
