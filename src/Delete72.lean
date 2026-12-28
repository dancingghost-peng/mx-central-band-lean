import Residual72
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
open MX54 (high_room tlarge)
open MX55 (bad1 bad2 has_multiple exceptional sum_phi gain)
open MX50 (Divs)
open MX71 (scaled)
variable {Q : Finset ℕ}
def lost (H X : ℕ) (e : MX48.Ax) (t : ℕ) :=
  (active55 H t e).filter fun x => ¬x.prod.Coprime X

theorem lost_subset : lost H X e t ⊆ tile H e :=
  fun _ h => (mem_filter.mp (mem_filter.mp h).1).1

theorem lost_support (hx : H ≤ X) (ht : t ≤ H/2) :
    (lost H X e t).image Four.prod ⊆ bad1 H X ∪ bad2 H := by
  intro n hn
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hr⟩ := MX71.axes (lost_subset hx')
  obtain ⟨ha,hb⟩ := mem_filter.mp hx'
  have hle := (mem_filter.mp ha).2.2
  have hu : x.prod ≤ H := by omega
  rw [mem_union]
  left
  obtain ⟨p,pp,hk,hX⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
  have hd := hk
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hX,by omega⟩,
    hr p (Nat.mem_primeFactors.mpr ⟨pp,hd,hp.ne'⟩)⟩,has_multiple hp hu hd⟩

theorem lost_card (a : Room H) (hd : Divs H)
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
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hr⟩ := MX71.axes (lost_subset hx')
  have hu : x.prod ≤ H/2 := ((mem_filter.mp (mem_filter.mp hx').1).2.2).trans ht
  have h3 := (show x.prod ≤ H by omega).trans (Nat.le_self_pow (by decide : 3 ≠ 0) H)
  have h := MX53.few (by exact_mod_cast (show 1 < H from a.big)) hp h3 hr
  apply (Nat.cast_le.mpr (MX55.fiber_three _ hp)).trans
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) h _

theorem pruning (a : Room H) (hd : Divs H)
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
  apply (mul_le_mul_of_nonneg_right (lost_card a hd hx hX ht)
    (by positivity : 0 ≤ (5/4:ℝ)*MX50.T H)).trans
  calc
    _ = (5/2:ℝ)*MX53.B^3*(H/cut H*(MX50.T H)^2) := by ring
    _ ≤ _ := by gcongr;norm_num



def keep (H X t : ℕ) (e : MX48.Ax) :=
  (active55 H t e).filter (fun x => x.prod.Coprime X)

def unitSum (H X t q : ℕ) (e : MX48.Ax) : ℝ :=
  -(1:ℝ)/4 * ∑ x ∈ keep H X t e, residue X q x.prod

theorem unscale (H X t q : ℕ) (e : MX48.Ax) :
    scaled H X t q e = unitSum H X t q e + signedRows (lost H X e t) X q t := by
  rw [scaled,MX55.raw_tile,unitSum,keep,
    ←sum_filter_add_sum_filter_not (active55 H t e) (fun x => x.prod.Coprime X)
      (fun x => residue X q x.prod),mul_add]
  congr 1
  rw [mul_sum,signedRows]
  apply sum_congr rfl
  intro x hx
  have := (mem_filter.mp (mem_filter.mp hx).1).2
  rw [if_pos (by omega)]

def skip (H X t q : ℕ) (e : MX48.Ax) :=
  -(1:ℂ)/4 * highTile H t X q e - (unitSum H X t q e:ℂ)

theorem strip (a : Room H) (dv : Divs H) (sw : MX54.PrimeSW H)
    (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2)
    (hq : Q ⊆ Icc 1 H) (hc : ∀ q ∈ Q, X.Coprime q) (e : MX48.Ax) :
    ∑ q ∈ Q, ‖skip H X t q e‖ ≤ (1+3*MX53.B^3)*size H 18 := by
  have h3 := (boundary_bound (lost H X e t) Q (by have := a.big; omega : t < X)).trans
    (pruning a dv hx hu ht hq)
  apply le_trans (b:= ∑ q ∈ Q, (1/4*(size H 196/q.totient) +
    |signedRows (lost H X e t) X q t|))
  · apply sum_le_sum
    intro q hq'
    have h := MX55.tile_diff (e:=e) sw a (by omega : t ≤ H) (mem_Icc.mp (hq hq')).1
      (mem_Icc.mp (hq hq')).2 (hc q hq')
    have hf : skip H X t q e =
        -(1:ℂ)/4 * (highTile H t X q e - (tileSum H X t q e:ℂ)) +
          (signedRows (lost H X e t) X q t:ℂ) := by
      have he := congrArg Complex.ofReal (unscale H X t q e)
      simp only [scaled,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_neg,
        Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_add] at he
      rw [skip,mul_sub,he]
      ring
    rw [hf]
    apply (norm_add_le ..).trans
    rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_sub_rev,
      show ‖-(1:ℂ)/4‖=(1:ℝ)/4 by norm_num]
    exact add_le_add_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/4)) _
  rw [sum_add_distrib,←mul_sum]
  linarith only [h3,MX71.low_cost a hq]
end MX72
