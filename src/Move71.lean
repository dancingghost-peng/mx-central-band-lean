import Tile71
import Perm71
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

theorem one_high (a : Room H) (sw : MX54.PrimeSW H) (ht : t ≤ H/2)
    (hq : 0 < q) (hu : q ≤ H) (hx : X.Coprime q) :
    ‖-(1:ℂ)/4 * highTile H t X q e‖ ≤ |scaled H X t q e| + size H 196 / q.totient := by
  have h := MX55.tile_diff (e:=e) sw a (by omega : t ≤ H) hq hu hx
  have he : ‖(-(1:ℂ)/4 * (tileSum H X t q e:ℂ))‖ = |scaled H X t q e| := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,scaled,abs_mul]
    norm_num
  rw [← he,←sub_le_iff_le_add']
  apply (norm_sub_norm_le ..).trans
  rw [←mul_sub,norm_mul,norm_sub_rev]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖-(1:ℂ)/4‖ ≤ 1)).trans h

theorem low_cost (a : Room H) (hq : Q ⊆ Icc 1 H) :
    ∑ q ∈ Q, size H 196 / q.totient ≤ 4 * size H 18 := by
  have hl := a.pos
  calc
    _ = size H 196 * Grid.mainCost Q := by
      unfold Grid.mainCost
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      rw [←mul_div_assoc,mul_one]
    _ ≤ size H 196 * (4 * logScale H^2) :=
      mul_le_mul_of_nonneg_left (MX55.sum_phi a hq) (by unfold size;positivity)
    _ = 4 * size H 194 := by unfold size;field_simp
    _ ≤ _ := by
      unfold size
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_right₀ a.oneL (by decide))) (by norm_num)

def cost : ℝ := 5+43*MX53.B^3

theorem transfer71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) → ∀ e ∈ Ttags H,
    (∑ q ∈ band (moduli H X B) d, ‖-(1:ℂ)/4 * highTile H t X q e‖) ≤
      cost * size H 18 := by
  filter_upwards [tile71 base arith refs ls sw B,MX53.room53,
    MX54.exclude (MX69.old_intervals sw)] with H h a hp
  intro X t d hx hu ht hb e he
  obtain ⟨σ,⟨w⟩⟩ := (mem_filter.mp he).2
  let S := band (moduli H X B) d
  have q0 : S ⊆ Icc 1 H := (filter_subset ..).trans (MX55.small_moduli H X B)
  have h1 := h hx hu ht hb w
  have h2 := low_cost a q0
  apply le_trans (b:=∑ q ∈ S, (|scaled H X t q (oriented e σ)| + size H 196 / q.totient))
  · apply sum_le_sum
    intro q hq
    have hh := mem_Icc.mp (q0 hq)
    have hc : X.Coprime q := (mem_filter.mp (mem_filter.mp hq).1).2.2.1
    rw [scaled,←rotate]
    exact one_high a hp ht hh.1 hh.2 hc
  rw [sum_add_distrib]
  exact (add_le_add h1 h2).trans (le_of_eq (by unfold cost;ring))
end MX71
