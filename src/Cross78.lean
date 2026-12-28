import Fill78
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

def added (H X t : ℕ) (e : Ax) (K : ℝ) (i : ℕ) : Finset Mark :=
  (full H X t e K i).sigma (fun _ => extra H X K i)
def uncut (H X t q : ℕ) (e : Ax) (K : ℝ) (i : ℕ) :=
  ∑ z ∈ full H X t e K i, ∑ p ∈ fill H X K i, residue X q (val z*p)
def standard (H X t q : ℕ) (e : Ax) (K : ℝ) (i : ℕ) :=
  ∑ m ∈ Icc 1 t, alpha H X t e K i m * ∑ p ∈ fill H X K i, residue X q (m*p)

theorem standard_eq (hi : i ∈ keys H X K) (t q : ℕ) (e : Ax) :
    uncut H X t q e K i = standard H X t q e K i := by
  rw [uncut,←sum_fiberwise_of_maps_to (s:=full H X t e K i) (t:=Icc 1 t) (g:=val)
    (fun _ h => size_row hi h),standard]
  apply sum_congr rfl
  intro m _
  rw [alpha,←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro z hz
  rw [(mem_filter.mp hz).2]

theorem uncouple (H X t q : ℕ) (e : Ax) (K : ℝ) :
    (∑ i ∈ keys H X K, standard H X t q e K i) = flat H X t q e K +
    ∑ i ∈ keys H X K, read X (added H X t e K i) q := by
  rw [flat,←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [←standard_eq hj,uncut,read,added,sum_sigma,←sum_add_distrib]
  apply sum_congr rfl
  intro z _
  rw [extra,add_comm]
  exact (sum_sdiff (subset_fill H X K j)).symm

theorem spoil (hk : 0<K) (ht : t<X) (H : ℕ) (e : Ax) (i : ℕ) :
    (added H X t e K i).image pos ⊆ spoiled (y0 H) X := by
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨hz,hp⟩ := mem_sigma.mp hx
  obtain ⟨hm,hu⟩ := restored_support hz (mem_sdiff.mp hp).1
  obtain ⟨ha,hb⟩ := edge_prime hk (by omega : 0<X) hp
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(Nat.zero_le _).trans_lt hm,hu.trans_lt ht⟩,
    x.2,ha,hb,dvd_mul_left _ _⟩

theorem add_price (T : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ}
    {K : ℝ} (e : Ax) (i : ℕ), H ≤ X → X < 2*H → Q ⊆ Icc 1 X → t ≤ H/2 → 0 < K →
    (∑ q ∈ Q, |read X (added H X t e K i) q|) ≤ H/logScale H^T := by
  filter_upwards [MX76.environs 0,tax_table (T+1),
    MX76.grow76.eventually (eventually_ge_atTop MX53.B)] with H h hg hb
  intro X t Q K e i hl hu hs ht hk
  have hn := h.room.big
  have hi : t<X := by omega
  have hp := h.room.pos
  have hd := spoil hk hi H e i
  have hr : FromRows (J H X t e) (added H X t e K i) := fun x hx =>
    (mem_product.mp (mem_filter.mp (mem_sigma.mp hx).1).1).1
  apply (projected h.room (MX77.cols ht X e).2 hr (hd.trans (filter_subset _ _)) Q).trans
  have hz : taxP X ((added H X t e K i).image pos) Q ≤ tax (y0 H) X Q := by
    exact sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ =>
      mul_nonneg (sq_nonneg _) (sum_nonneg (fun _ _ => abs_nonneg _)))
  apply (mul_le_mul_of_nonneg_left (hz.trans (hg hl hu hs)) (by unfold MX53.B;positivity)).trans
  rw [Real.rpow_add hp,Real.rpow_one,←mul_div_assoc,←div_div,div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hp).mpr (by
    linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg H)])) (by positivity)
end MX78
