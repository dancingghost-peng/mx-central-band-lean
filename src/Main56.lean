import Balance56
open Finset Filter
noncomputable section
namespace MX56
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
open Real
open MX53 MX54 MX55
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

open scoped Topology
open MX19.Estimate.Spec

def expense56 (base : ℝ) (H : ℕ) := (36*(constant+1)/base)/(logScale H)^6
def cost56 (base : ℝ) (H : ℕ) := cost55 base H + expense56 base H
theorem final_zero (base : ℝ) : Tendsto (cost56 base) atTop (𝓝 0) := by
  have h : Tendsto logScale atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have ht : Tendsto (expense56 base) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp h)
  simpa only [zero_add] using! (MX55.cost_zero base).add ht

theorem normalized56 (ls : LS) (p : PrimeIntervals) (w : Weil42) (b : ℝ) {base : ℝ} (hb : 0 < base) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H →
      |36*price55 H X b*(logScale H)^2/(base*H) -
       36*price56 H X b*(logScale H)^2/(base*H)| ≤ expense56 base H := by
  filter_upwards [MX56.price_difference ls p w b,room53] with H ht a
  intro X hx hX
  have hh : 0 < H := by have := a.big;omega
  have hl := a.pos
  rw [←sub_div,←sub_mul,←mul_sub,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<36),
    abs_of_nonneg (sq_nonneg (logScale H)),abs_of_pos (by positivity : 0 < base*H)]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ht X hx hX) (by norm_num)) (sq_nonneg _)) (by positivity : 0 ≤ base*H)).trans
  unfold size expense56
  exact le_of_eq (by field_simp)

theorem original56 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (p : PrimeIntervals)
    {base b η : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2) :
    ∀ᶠ H in atTop, ∀ X, H ≤ X → X < 2*H →
      ∀ (mask : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |mask q| ≤ 1) →
      |original H X (moduli H X b) (coeff mask bad) (singular base X) φ| ≤
        36*price56 H X b*(logScale H)^2/(base*H) + cost56 base H := by
  filter_upwards [MX55.original55 (b:=b) L A R ls p hb hd φ flat,normalized56 ls p R.weil b hb]
    with H ht hp
  intro X hx hX mask bad inst hm
  apply (ht X hx hX mask bad hm).trans
  have ha := (abs_le.mp (hp X hx hX)).2
  unfold cost56
  linarith only [ha]




end MX56
