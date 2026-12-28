import Bound78
import Cross78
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

def rect78 (H X t q : ℕ) := MX72.signed H X t q (stayed H t) +
  combine H X t q (fun e i q' => standard H X t q' e (K78 H) i)
def penalty (H X t q : ℕ) :=
  combine H X t q (fun e i => read X (added H X t e (K78 H) i))

theorem join78 (hc : (y0 H:ℝ) ≤ cut H) (X t q : ℕ) :
    MX72.signed H X t q (outside H) - rect78 H X t q =
      err H X t q (K78 H) - scatter H X t q (unit (y0 H) X) - penalty H X t q := by
  have hh : rect78 H X t q = remaining H X t q (K78 H) + penalty H X t q := by
    unfold rect78 remaining penalty combine flats
    simp_rw [uncouple]
    rw [sum_add_distrib,mul_add,add_assoc]
  rw [link hc,identity H X t q (K78 H),hh]
  ring

theorem lift_correction (B : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → Q ⊆ moduli H X B → t ≤ H/2 →
    (∑ q ∈ Q, |penalty H X t q|) ≤ H/logScale H^(3:ℝ) := by
  filter_upwards [MX53.room53,add_price 147] with H h a
  intro X t Q hl hu hs ht
  have hq : Q ⊆ Icc 1 X := by
    intro q hq
    obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp (hs hq)).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hk : 0 < K78 H := lt_of_lt_of_le (by norm_num) (grid_size h X).1
  exact combine_price h X t Q _ (fun e i => a e i hl hu hq ht hk)

theorem compare78 (B : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → Q ⊆ moduli H X B → t ≤ H/2 →
    (∑ q ∈ Q, |MX72.signed H X t q (outside H) - rect78 H X t q|) ≤ H/logScale H^(9/4:ℝ) := by
  filter_upwards [MX53.room53,edges B 3,whole B 3,lift_correction B,cut_ge]
    with H h ha hb hd hc
  intro X t Q hl hu hs ht
  apply le_trans _ ((add_le_add (add_le_add (ha hl hu hs ht) (hb hl hu hs ht))
    (hd hl hu hs ht)).trans (three h))
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [join78 hc]
  exact (abs_sub ..).trans (add_le_add_left (abs_sub ..) _)

theorem billed (B : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → Q ⊆ moduli H X B → t ≤ H/2 →
    (∑ q ∈ Q, |MX72.signed H X t q (outside H) - rect78 H X t q|) ≤ MX76.quota H B := by
  filter_upwards [MX76.environs B,compare78 B] with H h g
  intro X t Q hl hu hs ht
  apply MX76.price_quota h
  refine ⟨h.room,sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  rw [Real.rpow_one,show (-9/4:ℝ) = -(9/4) by ring,Real.rpow_neg h.room.pos.le,←div_eq_mul_inv]
  exact g hl hu hs ht
end MX78
