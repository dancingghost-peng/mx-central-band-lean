import Half71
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

theorem rect_sum (H X q : ℕ) (e : MX48.Ax) (a b : Four) :
    (∑ y ∈ rect H X e a b, residue X q (pn y.2 * y.1)) =
      half H X e a b true q + half H X e a b false q := by
  simp only [rect,sum_product,half,MX69.row,MX69.hits,one_mul,MX69.legs]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [divide]
  rfl

theorem cell_eq (hκ : κ ∈ (grid H X e hw).keys) (q : ℕ) :
    let a := border e W κ 0
    let b := border e W κ 1
    (∑ x ∈ (grid H X e hw).cell κ, residue X q x.prod) =
      half H X e a b true q + half H X e a b false q := by
  intro a b
  rw [←rect_sum]
  apply sum_bij' (fun x _ => tag x) (fun y _ => recov y)
    (fun _ h => (gem hκ).mp h) (fun y h => (gem hκ).mpr h)
    (fun _ _ => rfl) (fun _ _ => rfl)
  intro x _
  have hp : x.prod = pn (tag x).2 * (tag x).1 := by
    simp only [Four.prod,tag,pn,pk]
    ring
  rw [hp]

theorem good_eq (hκ : κ ∈ (grid H X e hw).good (Labels.lower H) t) (q : ℕ) :
    let a := border e W κ 0
    let b := border e W κ 1
    signedRows ((grid H X e hw).cell κ) X q t =
      -(1:ℝ)/4 * (half H X e a b true q + half H X e a b false q) := by
  intro a b
  obtain ⟨ha,hb⟩ := mem_filter.mp hκ
  have h := cell_eq ha q
  dsimp only at h
  unfold a b
  rw [←h,mul_sum,signedRows]
  refine sum_congr rfl fun x hx => ?_
  have hc := hb x hx
  exact if_pos ⟨by omega,hc.2⟩

theorem good_sum (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Witness H e)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (_ : ∀ q ∈ Q, X.Coprime q)
    {W : ℕ} {hw : 0 < W} {t : ℕ} {κ : Key}, κ ∈ (grid H X e hw).good (Labels.lower H) t →
      (∑ q ∈ MX48.band Q d, |signedRows ((grid H X e hw).cell κ) X q t|) ≤
        MX55.size H 200 := by
  filter_upwards [half_bound base arith refs ls sw B] with H h
  intro e Q d X w hm hq hb hx hu hX W hw t κ hk
  let a := border e W κ 0
  let b := border e W κ 1
  have ha := h w hm hq hb hx hu hX a b true
  have hc := h w hm hq hb hx hu hX a b false
  apply le_trans (b:= 1/4 * ∑ q ∈ MX48.band Q d, (|half H X e a b true q|+|half H X e a b false q|))
  · rw [mul_sum]
    apply sum_le_sum
    intro q _
    have he := good_eq hk q
    dsimp only at he
    rw [he,abs_mul,abs_div,abs_neg,abs_one,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num)
  rw [sum_add_distrib]
  have hp : 0 ≤ MX55.size H 200 := by unfold MX55.size;positivity
  linarith
end MX71
