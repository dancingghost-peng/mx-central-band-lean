import Gate55
open Finset Filter
noncomputable section
namespace MX55
open MX MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

open scoped Topology
open MX19.Estimate.Spec

def smallFee (base : ℝ) (H : ℕ) := (36/base)/(logScale H)^184
def finalCost (base : ℝ) (H : ℕ) := cost55 base H + smallFee base H
theorem final_zero (base : ℝ) : Tendsto (finalCost base) atTop (𝓝 0) := by
  have h : Tendsto logScale atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have ht : Tendsto (smallFee base) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 184 ≠ 0)).comp h)
  simpa only [zero_add] using! (MX55.cost_zero base).add ht

theorem high_normalized (p : PrimeIntervals) {base : ℝ} (hb : 0 < base) :
    ∀ᶠ H : ℕ in atTop, ∀ X b,
      |36*price55 H X b*(logScale H)^2/(base*H) -
       36*highPrice H X b*(logScale H)^2/(base*H)| ≤ smallFee base H := by
  filter_upwards [high_diff p,room53] with H ht a
  intro X b
  have hh : 0 < H := by have := a.big;omega
  have hl := a.pos
  rw [←sub_div,←sub_mul,←mul_sub,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<36),
    abs_of_nonneg (sq_nonneg (logScale H)),abs_of_pos (by positivity : 0 < base*H)]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ht X b) (by norm_num)) (sq_nonneg _)) (by positivity : 0 ≤ base*H)).trans
  unfold size smallFee
  exact le_of_eq (by field_simp)

theorem original_high (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (p : PrimeIntervals)
    {base b η : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2) :
    ∀ᶠ H in atTop, ∀ X, H ≤ X → X < 2*H →
      ∀ (mask : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |mask q| ≤ 1) →
      |original H X (moduli H X b) (coeff mask bad) (singular base X) φ| ≤
        36*highPrice H X b*(logScale H)^2/(base*H) + finalCost base H := by
  filter_upwards [MX55.original55 (b:=b) L A R ls p hb hd φ flat,high_normalized p hb]
    with H ht hp
  intro X hx hX mask bad inst hm
  apply (ht X hx hX mask bad hm).trans
  have ha := (abs_le.mp (hp X b)).2
  unfold finalCost
  linarith only [ha]



end MX55
