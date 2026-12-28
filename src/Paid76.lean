import Prices76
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

variable {x₁ x₂ α β γ δ ε : ℝ}

open MX48 (moduli bands band)

theorem totalU (e : Env H B) (hx : H ≤ X) (hu : X < 2*H) (hm : 2*(2*2^d) ≤ H) :
    U H (total H X d B) 1 (-9/4) := by
  have hq := e.c (by norm_num : (0:ℝ) ≤ 1/4) ((by norm_num : (1:ℝ)/4 ≤ 2).trans twoG)
  have h₁ := (e.damageU hu).add (e.pa hx hu hm (by positivity)) e.two rfl (by norm_num) le_rfl
  have h₂ := h₁.add (e.pb hx hu) e.two rfl (by norm_num [slack76]) le_rfl
  have h₃ := h₂.add (e.tc hm (by positivity)) e.two rfl le_rfl (by norm_num [slack76])
  exact ((hq.mul h₃).add (hq.mul (sizeU e.room 22)) e.two rfl le_rfl
    (by norm_num [slack76])).relax (by norm_num) (by norm_num [slack76])

def quota (H : ℕ) (B : ℝ) := (H:ℝ)/((logScale H)^2*saving H)/MX65.bill H B

theorem price_quota (e : Env H B) (a : U H x₁ 1 (-9/4)) : x₁ ≤ quota H B := by
  have hp := e.room.pos
  have hb : 0 < MX65.bill H B := by unfold MX65.bill;positivity
  have hbu : U H (MX65.bill H B) 0 slack76 :=
    ⟨e.room,hb.le,by simpa only [Real.rpow_zero,one_mul] using e.full⟩
  have ht := ((a.mul hbu).relax (γ:=1) (δ:= -(2+1/10)) (by norm_num)
    (by norm_num [slack76])).le
  rw [Real.rpow_one,Real.rpow_neg hp.le,Real.rpow_add hp,
    Real.rpow_two,←div_eq_mul_inv] at ht
  exact (le_div_iff₀ hb).mpr ht

theorem paid76 (wei : Weil42) (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    d ∈ bands (moduli H X B) →
    absolute H X t B (band (moduli H X B) d) ≤ quota H B := by
  filter_upwards [environs B,choose76 B,actual76 wei ls sw B] with H e g a
  intro X t d hx hu ht hd
  exact (a hx hu ht hd).trans (price_quota e (totalU e hx hu (actual_u e.room g hd)))

end MX76
