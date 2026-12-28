import Fiber71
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

open MX55 (bad1 bad2 active55 has_multiple exceptional sum_phi gain)
def lost (H X : ℕ) (e : MX48.Ax) (t : ℕ) :=
  (active55 H t e).filter fun x => ¬unit X x

theorem lost_subset : lost H X e t ⊆ tile H e :=
  fun _ h => (mem_filter.mp (mem_filter.mp h).1).1

theorem lost_support (hx : H ≤ X) (ht : t ≤ H/2) :
    (lost H X e t).image Four.prod ⊆ bad1 H X ∪ bad2 H := by
  intro n hn
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hr⟩ := axes (lost_subset hx')
  obtain ⟨ha,hb⟩ := mem_filter.mp hx'
  have hle := (mem_filter.mp ha).2.2
  have hu : x.prod ≤ H := by omega
  rw [mem_union]
  left
  unfold unit at hb
  obtain ⟨p,pp,hk,hX⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
  have he : x.u*x.v*x.j ∣ x.prod := ⟨x.k,by unfold Four.prod;ring⟩
  have hd := hk.trans he
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hX,by omega⟩,
    hr p (Nat.mem_primeFactors.mpr ⟨pp,hd,hp.ne'⟩)⟩,has_multiple hp hu hd⟩

theorem lost_card (a : Room H) (hd : Divs H) (w : Witness H e)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) :
    ((lost H X e t).card:ℝ) ≤ 2*(MX50.T H*(H/cut H))*MX53.B^3 := by
  let S := lost H X e t
  have hs : (S.image Four.prod).card ≤ (bad1 H X ∪ bad2 H).card :=
    card_le_card (lost_support hx ht)
  have hb := MX53.bp
  apply le_trans _ (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hs).trans (exceptional a hd hX)) (by positivity : 0 ≤ MX53.B^3))
  change (S.card:ℝ) ≤ _
  rw [←mul_one (S.card:ℝ),←nsmul_eq_mul,←sum_const,
    ←sum_fiberwise_of_maps_to (g:=Four.prod) (t:=S.image Four.prod)
      (fun x hx => mem_image_of_mem _ hx),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro n hn
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact fiber71 a w (s:=S) lost_subset hn

theorem pruning (a : Room H) (hd : Divs H) (w : Witness H e)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) (hq : Q ⊆ Icc 1 H) :
    boundaryCharge (lost H X e t) Q X ≤ 3*MX53.B^3*size H 18 := by
  have hh := a.big
  have hh' : 0 < H := by omega
  have hl := a.pos
  have hb := MX53.bp
  have hc : 0 < cut H := by unfold cut;positivity
  have ht' : 1 ≤ MX50.T H := tlarge a
  have htau (x : Four) : ((X-x.prod).divisors.card:ℝ) ≤ MX50.T H := by
    apply hd
    exact (show X-x.prod ≤ H^2 by nlinarith [Nat.sub_le X x.prod]).trans
      (Nat.pow_le_pow_right hh' (by decide))
  have hs : Grid.mainCost Q ≤ 4*MX50.T H :=
    (sum_phi a hq).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ a.oneL
      (by decide : 2 ≤ 400)).trans a.drift) (by norm_num))
  have hm : (H:ℝ)/cut H*(MX50.T H)^2 ≤ size H 18 := by
    rw [size,div_mul_eq_mul_div,div_le_div_iff₀ hc (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (gain a) (by positivity)
  unfold boundaryCharge
  apply le_trans (b:=∑ _x ∈ lost H X e t, (5/4:ℝ)*MX50.T H)
  · apply sum_le_sum
    intro x _
    change 1/4*((↑(X-x.prod).divisors.card:ℝ)+Grid.mainCost Q) ≤ _
    linarith [htau x]
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (lost_card a hd w hx hX ht)
    (by positivity : 0 ≤ (5/4:ℝ)*MX50.T H)).trans
  calc
    _ = (5/2:ℝ)*MX53.B^3*(H/cut H*(MX50.T H)^2) := by ring
    _ ≤ _ := by gcongr;norm_num


end MX71
