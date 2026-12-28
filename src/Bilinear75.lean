import Mass75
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

structure Side (H Y M : ℕ) : Prop where
  pos : 0 < M
  hi : M ≤ 2*H
  space : (Y:ℝ)*logScale H^128 ≤ M

theorem bill (ls : LS) (h : MX53.Room H) (hm : Side H Y M) (hn : Side H Y N)
    (ha : ∀ n, ‖a n‖ ≤ MX53.B) (hb : ∀ n, ‖b n‖ ≤ MX53.B)
    (hu : Y ≤ H) (hs : Q ⊆ Icc 1 Y) :
    fare H Q (cross M N a b) ≤ rate H * (M:ℝ)*N := by
  have hp := hm.pos
  have hp' := hn.pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)*M*N)
  apply (algebra H M N a b Q).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left (total ls h ha hm.space hu hs) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (total ls h hb hn.space hu hs) (sq_nonneg _))).trans_eq (by ring)

open MX74 (period step_mass)
theorem step_factor (h : MX53.Room H) (hm : Side H Y M) :
    ∑ i ∈ range (period M), ‖MX74.weight M i‖ ≤ 5*logScale H^2 := by
  have hp := h.big
  have hu : period M ≤ 25*H := by have := hm.hi;unfold MX74.period;omega
  have hl := log_le_log (by exact_mod_cast MX74.pc M : 0 < (period M:ℝ))
    (by exact_mod_cast hu : (period M:ℝ) ≤ 25*H)
  exact (step_mass M).trans (mul_le_mul_of_nonneg_left ((add_le_add_right hl 1).trans h.scale)
    (by norm_num))

end MX75
