import Product71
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
    ∀ᶠ H : ℕ in atTop, ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Witness H e)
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
end MX71
