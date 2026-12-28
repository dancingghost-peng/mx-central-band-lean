import Grid71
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

theorem axes {x : Four} (hx : x ∈ tile H e) :
    0 < x.prod ∧ rough (cut H) x.prod := by
  obtain ⟨⟨hu,hv⟩,hk,hj⟩ := tile_mem.mp hx
  obtain ⟨a,ha⟩ := (mem_filter.mp hu).2
  obtain ⟨b,hb⟩ := (mem_filter.mp hv).2
  obtain ⟨c,hc⟩ := (mem_filter.mp hk).2
  obtain ⟨e,he⟩ := (mem_filter.mp hj).2
  exact ⟨by unfold Four.prod;positivity,rough_prod (rough_prod hc he) (rough_prod ha hb)⟩

theorem all_prod (a : Room H) (w : Witness H e) {x : Four} (hx : x ∈ tile H e) :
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


theorem fiber71 (a : Room H) (w : Witness H e)
    {s : Finset Four} (hs : s ⊆ tile H e) (hn : n ∈ s.image Four.prod) :
    ((s.filter (fun x => x.prod = n)).card:ℝ) ≤ MX53.B^3 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hr⟩ := axes (hs hx)
  have ht := few (by exact_mod_cast (show 1 < H from a.big)) hp (all_prod a w (hs hx)) hr
  apply (Nat.cast_le.mpr (fiber_three s hp)).trans
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) ht 3

theorem cap71 (a : Room H) (w : Witness H e) (X : ℕ) :
    ((grid H X e hw).cap:ℝ) ≤ MX53.B^3 := by
  apply (Nat.le_floor_iff (by have := MX53.bp; positivity : 0 ≤ MX53.B^3)).mp
  apply Finset.sup_le
  intro n hn
  exact Nat.le_floor (fiber71 a w (filter_subset (unit X) (tile H e)) hn)


theorem endpoint (a : Room H) (w : Witness H e) (hw : 0 < width H)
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


end MX71
