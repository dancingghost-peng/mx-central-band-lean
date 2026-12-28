import Low75
import Norm75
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

theorem orthogonal (hq : 0 < q) (hc : X.Coprime q) (H t : ℕ) (e : Ax) :
    (D H X t q e:ℂ) =
    (∑ χ ∈ (univ : Finset (Ch q)).erase 1, point H X t e q χ)/(q.totient:ℂ) := by
  rw [D,Complex.ofReal_sum]
  simp only [MX55.orth hq hc,point,profile,MX55.term,mul_sum,←sum_div]
  rw [sum_comm]

theorem both (h : MX53.Room H) (hd : MX50.Divs H) (sw : MX54.PrimeSW H)
    (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2) (hq : 0 < q) (hy : q ≤ H)
    (hc : X.Coprime q) (e : Ax) :
    |D H X t q e| ≤ lowConst*size H 196*(1/q.totient) +
      (∑ χ ∈ high H q, ‖profile H X t e q χ‖)/(q.totient:ℝ) := by
  have he := sum_filter_add_sum_filter_not ((univ : Finset (Ch q)).erase 1)
    (fun χ => χ.conductor ≤ barrier H) (fun χ => ‖point H X t e q χ‖)
  simp only [not_le] at he
  rw [←Real.norm_eq_abs,←Complex.norm_real,orthogonal hq hc,norm_div,Complex.norm_natCast,
    ←div_eq_mul_one_div,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_sum_le ..).trans
  rw [←he]
  apply add_le_add (low_all h hd sw hx hu ht hq hy e)
  apply sum_le_sum
  intro χ _
  rw [point,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

theorem rejoin (h : MX53.Room H) (hd : MX50.Divs H) (sw : MX54.PrimeSW H)
    (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2)
    (hs : Q ⊆ Icc 1 H) (hc : ∀ q ∈ Q, X.Coprime q) (e : Ax) :
    (∑ q ∈ Q, |D H X t q e|) ≤ 4*lowConst*size H 194 + fare H Q (profile H X t e) := by
  apply (sum_le_sum fun q hq => both h hd sw hx hu ht (mem_Icc.mp (hs hq)).1
    (mem_Icc.mp (hs hq)).2 (hc q hq) e).trans
  rw [sum_add_distrib,←mul_sum]
  apply add_le_add_left
  have hp := h.pos
  have hb := MX53.bp
  have hl : (∑ q ∈ Q, 1/(q.totient:ℝ)) ≤ (2*logScale H)^2 := by
    apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    apply (MX54.totients H).trans
    exact pow_le_pow_left₀ (by linarith [h.one]) (by linarith [h.oneL,h.lo]) _
  exact (mul_le_mul_of_nonneg_left hl (by unfold lowConst size;positivity :
    0 ≤ lowConst * size H 196)).trans_eq (by unfold size;field_simp;ring)

end MX75
