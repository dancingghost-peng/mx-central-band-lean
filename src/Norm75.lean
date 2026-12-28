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

def fare (H : ℕ) (Q : Finset ℕ) (f : (s : ℕ) → Ch s → ℂ) :=
  ∑ q ∈ Q, (∑ χ ∈ high H q, ‖f q χ‖)/(q.totient:ℝ)

theorem fare_nn (H : ℕ) (Q : Finset ℕ) (f : (s : ℕ) → Ch s → ℂ) :
    0 ≤ fare H Q f := by unfold fare;positivity

theorem minus (H : ℕ) (Q : Finset ℕ) (f g : (s : ℕ) → Ch s → ℂ) :
    fare H Q (fun q χ => f q χ - g q χ) ≤ fare H Q f + fare H Q g := by
  unfold fare
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [←add_div,←sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => norm_sub_le ..) (by positivity)

theorem expand (H : ℕ) (Q : Finset ℕ) (S : Finset ℕ) (w : ℕ → ℂ)
    (u : ℕ → (s : ℕ) → Ch s → ℂ) :
    fare H Q (fun q χ => ∑ i ∈ S, w i * u i q χ) ≤
      ∑ i ∈ S, ‖w i‖ * fare H Q (u i) := by
  simp only [fare,mul_sum,←mul_div_assoc]
  rw [sum_comm (s:=S)]
  apply sum_le_sum
  intro q _
  rw [←sum_div,sum_comm (s:=S)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro χ _
  simpa only [norm_mul] using norm_sum_le S (fun i => w i * u i q χ)

def cross (M N : ℕ) (a b : ℕ → ℂ) (s : ℕ) (χ : Ch s) := wave a M χ * wave b N χ

theorem algebra (H M N : ℕ) (a b : ℕ → ℂ) (Q : Finset ℕ) :
    (2:ℝ)*M*N * fare H Q (cross M N a b) ≤
      (N:ℝ)^2*(∑ q ∈ Q, energy a H M q) + (M:ℝ)^2*(∑ q ∈ Q, energy b H N q) := by
  simp only [fare,cross,energy,mul_sum,←mul_div_assoc]
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [←add_div,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro χ _
  rw [norm_mul]
  nlinarith only [sq_nonneg ((N:ℝ)*‖wave a M χ‖-(M:ℝ)*‖wave b N χ‖)]

end MX75
