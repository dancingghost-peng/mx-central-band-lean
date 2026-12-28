import Fiber71
import Prune71
import Multiplicity71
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

namespace K1
def unit (X : ℕ) (x : Four) := (x.k*x.j).Coprime X

def body (H X : ℕ) (e : MX48.Ax) := (tile H e).filter (unit X)

def grid (H X : ℕ) (e : MX48.Ax) (hw : 0 < W) : Grid where
  all := body H X e
  labels := {0}
  label := fun _ => 0
  base := fun _ => low e
  W := W
  hw := hw
  member := fun _ _ => mem_singleton_self _
  span := by
    intro x hx
    obtain ⟨⟨hu,hv⟩,hk,hj⟩ := tile_mem.mp (mem_filter.mp hx).1
    exact ⟨Labels.axis_span hu ⟨by dsimp [low,MX48.row]; positivity,le_rfl⟩,
      Labels.axis_span hj ⟨by dsimp [low,MX48.row]; positivity,le_rfl⟩,
      Labels.axis_span hk ⟨by dsimp [low,MX48.row]; positivity,le_rfl⟩,
      Labels.axis_span hv ⟨by dsimp [low,MX48.row]; positivity,le_rfl⟩⟩


theorem all_prod (a : Room H) (w : Single H e) {x : Four} (hx : x ∈ tile H e) :
    x.prod ≤ H^3 := by
  let y := w.x
  have hy' := w.mem
  have ht : y.prod ≤ H/2 := w.hi
  have hx' := hx
  obtain ⟨⟨u,v⟩,k,j⟩ := tile_mem.mp hx'
  obtain ⟨⟨u',v'⟩,k',j'⟩ := tile_mem.mp hy'
  have step {l m r : ℕ} (h : m ∈ roughAxis H l (2*l)) (g : r ∈ roughAxis H l (2*l)) :
      m ≤ 2*r :=
    (mem_Ico.mp (mem_filter.mp h).1).2.le.trans (Nat.mul_le_mul_left _ (mem_Ico.mp (mem_filter.mp g).1).1)
  have hH : 10 ≤ H := by exact_mod_cast (high_room a).2.1
  calc
    x.prod ≤ (2*y.k*(2*y.j))*(2*y.u*(2*y.v)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (step k k') (step j j')) (Nat.mul_le_mul (step u u') (step v v'))
    _ = 16*y.prod := by unfold Four.prod; ring
    _ ≤ 16*H := by omega
    _ ≤ H^3 := by rw [pow_succ]; exact Nat.mul_le_mul_right H (by nlinarith)


theorem fiber71 (a : Room H) (w : Single H e)
    {s : Finset Four} (hs : s ⊆ tile H e) (hn : n ∈ s.image Four.prod) :
    ((s.filter (fun x => x.prod = n)).card:ℝ) ≤ MX53.B^3 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hr⟩ := axes (hs hx)
  have ht := few (by exact_mod_cast (show 1 < H from a.big)) hp (all_prod a w (hs hx)) hr
  apply (Nat.cast_le.mpr (fiber_three s hp)).trans
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) ht 3

theorem cap71 (a : Room H) (w : Single H e) (X : ℕ) :
    ((grid H X e hw).cap:ℝ) ≤ MX53.B^3 := by
  apply (Nat.le_floor_iff (by have := MX53.bp; positivity : 0 ≤ MX53.B^3)).mp
  apply Finset.sup_le
  intro n hn
  exact Nat.le_floor (fiber71 a w (filter_subset (unit X) (tile H e)) hn)


theorem endpoint (a : Room H) (w : Single H e) (hw : 0 < width H)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) (hq : Q ⊆ Icc 1 H) :
    (grid H X e hw).endpoint Q X t ≤ 40*MX53.B^3*size H 18 := by
  let g := grid H X e hw
  have hw' : (g.width t:ℝ) ≤ 32*size H (2*18+4) := by
    change (↑(2*(15*t/width H+1)):ℝ) ≤ _
    push_cast
    exact width_le a ht
  have hb := MX53.bp
  unfold Grid.endpoint
  apply (mul_le_mul (div_le_div_of_nonneg_right (cap71 (hw:=hw) a w X) (by norm_num : (0:ℝ) ≤ 4))
    (short_bound a hx hX hq hw') (by unfold Grid.mainCost;positivity) (by positivity)).trans
  exact le_of_eq (by ring)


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
  have he : x.k*x.j ∣ x.prod := dvd_mul_right ..
  have hd := hk.trans he
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hX,by omega⟩,
    hr p (Nat.mem_primeFactors.mpr ⟨pp,hd,hp.ne'⟩)⟩,has_multiple hp hu hd⟩

theorem lost_card (a : Room H) (hd : Divs H) (w : Single H e)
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

theorem pruning (a : Room H) (hd : Divs H) (w : Single H e)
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



end K1
end MX71
