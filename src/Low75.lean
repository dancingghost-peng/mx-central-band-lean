import Character75
open Finset Filter
noncomputable section
namespace MX75
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags)
open MX73 (allowed primes liftD changes old price)
open MX74 (floorSide gap chargeTag Sieve)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t : ℕ} {P : Finset ℕ} {B : ℝ}

open MX54 (Ch prim LS)
open MX55 (barrier size)
open MX72 (keep D)
open MX48 (Ax)
variable {a b : ℕ → ℂ} {v q Y j : ℕ} {e : Ax} {Q : Finset ℕ}

variable {f g : (s : ℕ) → Ch s → ℂ}
open MX74 (I J m0 n0 number_zero step_mass weight period lowerWave upperWave)
open MX73.Shift (E)
variable {A C : Finset Two}

open MX55 (lowSet active55)
open MX72 (lost)
def profile (H X t : ℕ) (e : Ax) (q : ℕ) (χ : Ch q) :=
  ∑ x ∈ keep H X t e, χ x.prod
def point (H X t : ℕ) (e : Ax) (q : ℕ) (χ : Ch q) :=
  (starRingEnd ℂ) (χ X)*profile H X t e q χ

theorem old_lost (h : MX53.Room H) (hd : MX50.Divs H)
    (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2) (e : Ax) :
    ((lost H X e t).card:ℝ) ≤ 2*MX53.B^3*size H 396 := by
  have hp := h.pos
  have cutp : 0 < MX48.cut H := by
    have hh : 0 < H := by have := h.big;omega
    unfold MX48.cut;positivity
  have hg : MX50.T H * logScale H^396 ≤ MX48.cut H := by
    calc
      _ ≤ MX50.T H * MX50.T H :=
        mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h.oneL (by decide)).trans h.drift)
          (zero_le_one.trans (MX54.tlarge h))
      _ ≤ MX48.cut H := by
        rw [←sq]
        exact (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h.oneL)).trans (MX55.gain h)
  have hb := MX53.bp
  apply (MX72.lost_card h hd hx hu ht).trans
  rw [show 2*(MX50.T H*((H:ℝ)/MX48.cut H))*MX53.B^3 =
    2*MX53.B^3 * (H*MX50.T H/MX48.cut H) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [size,div_le_div_iff₀ cutp (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

def lowConst := 1+2*MX53.B^3

theorem low_mode (h : MX53.Room H) (hd : MX50.Divs H) (sw : MX54.PrimeSW H)
    (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2) (hq : 0 < q) (hy : q ≤ H)
    (χ : Ch q) (hc : χ ∈ lowSet H q) (e : Ax) :
    ‖point H X t e q χ‖ ≤ lowConst * size H 396 := by
  have he := sum_filter_add_sum_filter_not (active55 H t e) (fun x => x.prod.Coprime X)
    (fun x => χ x.prod)
  have hh : point H X t e q χ = MX55.signal H t X e χ -
      (starRingEnd ℂ) (χ X) * ∑ x ∈ lost H X e t, χ x.prod := by
    rw [point,profile,keep,MX55.signal,lost,←he,mul_add,add_sub_cancel_right]
  rw [hh]
  apply (norm_sub_le ..).trans
  rw [norm_mul,Complex.norm_conj,lowConst,add_mul,one_mul]
  apply add_le_add (MX55.small_signal sw h (by omega : t ≤ H) hq hy χ hc)
  apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
  apply (norm_sum_le ..).trans
  apply (sum_le_sum fun x _ => χ.norm_le_one (x.prod:ZMod q)).trans
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact old_lost h hd hx hu ht e

theorem low_all (h : MX53.Room H) (hd : MX50.Divs H) (sw : MX54.PrimeSW H)
    (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2) (hq : 0 < q) (hy : q ≤ H) (e : Ax) :
    (∑ χ ∈ lowSet H q, ‖point H X t e q χ‖) ≤ lowConst * size H 196 := by
  have hb := MX53.bp
  have hp := h.pos
  apply (sum_le_sum fun χ hc => low_mode h hd sw hx hu ht hq hy χ hc e).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (MX55.small_number hq H)
    (by unfold lowConst size;positivity : 0 ≤ lowConst*size H 396)).trans
  exact le_of_eq (by unfold size;field_simp)

end MX75
