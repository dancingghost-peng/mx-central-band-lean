import OneCell71
import Tile71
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
open MX48 (moduli bands band oriented Perm undo preserve invert)
open MX55 (active55 tileSum highTile activeTags)

namespace K1
theorem count_keys (a : Room H) (hw : 0 < width H) (X t : ℕ) (e : MX48.Ax) :
    (((grid H X e hw).good (Labels.lower H) t).card:ℝ) ≤ logScale H^164 := by
  have hg := (grid H X e hw).count
  have hk : ((grid H X e hw).good (Labels.lower H) t).card ≤ (2*width H)^4 :=
    (card_filter_le ..).trans (hg.trans (by
      change ({0}:Finset ℕ).card * (2*width H)^4 ≤ _
      simp))
  apply (Nat.cast_le.mpr hk).trans
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,show 164=41*4 by decide,pow_mul]
  have hx : (width H:ℝ) ≤ logScale H^40+1 := (Nat.ceil_lt_add_one (by positivity)).le
  apply pow_le_pow_left₀ (by positivity)
  rw [show 41=40+1 by decide,pow_succ]
  have ha : 4 ≤ logScale H := by linarith [a.large]
  nlinarith [one_le_pow₀ a.oneL (n:=40),mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ logScale H^40)]

def interior (H X : ℕ) (e : MX48.Ax) (hw : 0 < width H) (t q : ℕ) :=
  let g := grid H X e hw
  ∑ κ ∈ g.good (Labels.lower H) t, signedRows (g.cell κ) X q t

theorem inside71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Single H e)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (_ : ∀ q ∈ Q, X.Coprime q)
    (hw : 0 < width H) (t : ℕ),
    (∑ q ∈ MX48.band Q d, |interior H X e hw t q|) ≤ size H 18 := by
  filter_upwards [good_sum base arith refs ls sw B,MX53.room53] with H h a
  intro e Q d X w hm hq hb hx hu hX hw t
  have hp := a.pos
  let g := grid H X e hw
  apply le_trans (b:=∑ q ∈ MX48.band Q d, ∑ κ ∈ g.good (Labels.lower H) t,
    |signedRows (g.cell κ) X q t|)
  · exact sum_le_sum fun q _ => abs_sum_le_sum_abs .. 
  rw [sum_comm]
  apply le_trans (b:=∑ _κ ∈ g.good (Labels.lower H) t, size H 200)
  · exact sum_le_sum fun κ hk => h w hm hq hb hx hu hX hk
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (count_keys a hw X t e)
    (show 0 ≤ size H 200 by unfold size;positivity)).trans
  unfold size
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_right_comm,←pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.oneL (by decide)) (by positivity)
theorem split71 (hw : 0 < width H) :
    scaled H X t q e = (interior H X e hw t q +
      signedRows ((grid H X e hw).fringe (Labels.lower H) t) X q t) +
        signedRows (lost H X e t) X q t := by
  have h : scaled H X t q e = signedRows (active55 H t e) X q t := by
    rw [scaled,MX55.raw_tile,mul_sum,signedRows]
    apply sum_congr rfl
    intro x hx
    have := (mem_filter.mp hx).2
    rw [if_pos (by omega)]
  have he : (active55 H t e).filter (unit X) =
      (grid H X e hw).active (Labels.lower H) t := by
    ext x
    simp only [active55,Grid.active,grid,body,mem_filter]
    tauto
  rw [h,show signedRows (active55 H t e) X q t =
      signedRows ((active55 H t e).filter (unit X)) X q t + signedRows (lost H X e t) X q t from
        (sum_filter_add_sum_filter_not (active55 H t e) (unit X)
          (fun x => if 1 ≤ x.prod ∧ x.prod ≤ t then -(1:ℝ)/4 * residue X q x.prod else 0)).symm,
    he, Grid.split]
  rfl

theorem tile71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) → ∀ {e : MX48.Ax}, Single H e →
    (∑ q ∈ band (moduli H X B) d, |scaled H X t q e|) ≤
      (1+43*MX53.B^3)*size H 18 := by
  filter_upwards [inside71 base arith refs ls sw B,MX53.room53,MX50.divs] with H h a dv
  intro X t d hx hu ht hb e w
  have hh := a.big
  have hl := a.pos
  have hw : 0 < width H := Nat.ceil_pos.mpr (by positivity)
  let S := band (moduli H X B) d
  let g := grid H X e hw
  have q0 : S ⊆ Icc 1 H := (filter_subset ..).trans (MX55.small_moduli H X B)
  have htX : t < X := by omega
  have h1 := h w (fun _ hq => (mem_filter.mp hq).2.1) (MX48.moduli_gt H X B)
    hb hx hu (fun _ hq => (mem_filter.mp hq).2.2.1) hw t
  have h2 := (g.endpoint_le S (Labels.lower H) htX).trans (endpoint a w hw hx hu ht q0)
  have h3 := (boundary_bound (lost H X e t) S htX).trans (pruning a dv w hx hu ht q0)
  apply le_trans (b:= ∑ q ∈ S, ((|interior H X e hw t q| +
      |signedRows (g.fringe (Labels.lower H) t) X q t|) + |signedRows (lost H X e t) X q t|))
  · apply sum_le_sum
    intro q _
    rw [split71 hw]
    exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
  rw [sum_add_distrib,sum_add_distrib]
  exact (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq (by ring))

end K1
end MX71
