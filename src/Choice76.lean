import Test76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

open MX73 (once goodV)
open MX75 (chosen)
open MX72 (switched)
variable {y z w a b i j : ℕ}

def s0 (L : ℝ) := L^(1/1000000:ℝ)
def a0 (L : ℝ) := L^(4/10:ℝ)
def b0 (L : ℝ) := L^(5/10:ℝ)
def c0 (L : ℝ) := L^(95/100:ℝ)
def k0 (L : ℝ) := ⌊L^(2/100:ℝ)⌋₊

theorem choose76 (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, Suitable (logScale H) B (s0 (logScale H)) (a0 (logScale H))
      (b0 (logScale H)) (c0 (logScale H)) (k0 (logScale H)) := by
  refine grow76.eventually (p:=fun L => Suitable L B (s0 L) (a0 L) (b0 L) (c0 L) (k0 L)) ?_
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1,exceed (by norm_num : (0:ℝ) < 1/1000000) (10*(|B|+600)),
    powergap (by norm_num : (95/100:ℝ)<1) 100,
    powergap (by norm_num : (2/100:ℝ)+4/10 < 5/10) 8,
    powergap (by norm_num : (2/100:ℝ)+95/100 < 1) 20] with L hlog hL hs hc ha hb
  have hp : 0 < L := by linarith
  have hk : (k0 L:ℝ) ≤ L^(2/100:ℝ) := Nat.floor_le (by positivity)
  rw [Real.rpow_one] at hc
  rw [Real.rpow_add hp] at ha
  rw [Real.rpow_one,Real.rpow_add hp] at hb
  refine ⟨hlog,?_,Real.rpow_le_rpow_of_exponent_le hL (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num),?_,?_,?_⟩
  · unfold guard s0
    linarith
  · unfold c0;linarith
  · push_cast
    unfold a0 b0
    linarith [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ L^(4/10:ℝ))]
  · push_cast
    unfold c0
    linarith [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ L^(95/100:ℝ))]

end MX76
