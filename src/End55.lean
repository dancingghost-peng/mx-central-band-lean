import Price55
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

def expense55 (base : ℝ) (H : ℕ) := (36*C55/base)/(logScale H)^6
def cost55 (base : ℝ) (H : ℕ) := cost54 base H + expense55 base H

theorem expense_zero (base : ℝ) : Tendsto (expense55 base) atTop (𝓝 0) := by
  have h : Tendsto logScale atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp h)

theorem cost_zero (base : ℝ) : Tendsto (cost55 base) atTop (𝓝 0) := by
  simpa only [zero_add] using! (MX54.cost_zero base).add (MX55.expense_zero base)

theorem normalized55 {base : ℝ} (hb : 0 < base) (b : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ hw : 0 < width H,
      |36*price54 H hw X (moduli_gt H X b)*(logScale H)^2/(base*H) -
       36*price55 H X b*(logScale H)^2/(base*H)| ≤ expense55 base H := by
  filter_upwards [MX55.price_difference b,room53] with H ht a
  intro X hx hX hw
  have hh : 0 < H := by have := a.big;omega
  have hl := a.pos
  obtain ⟨h₁,h₂⟩ := ht X hx hX hw
  rw [←sub_div,←sub_mul,←mul_sub,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<36),
    abs_of_nonneg (sq_nonneg (logScale H)),abs_of_pos (by positivity : 0 < base*H),abs_of_nonneg h₁]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂
    (by norm_num)) (sq_nonneg _)) (by positivity : 0 ≤ base*H)).trans
  unfold size expense55
  exact le_of_eq (by field_simp)
theorem original55 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (p : PrimeIntervals)
    {base b η : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2) :
    ∀ᶠ H in atTop, ∀ X, H ≤ X → X < 2*H →
      ∀ (mask : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |mask q| ≤ 1) →
      |original H X (moduli H X b) (coeff mask bad) (singular base X) φ| ≤
        36*price55 H X b*(logScale H)^2/(base*H) + cost55 base H := by
  filter_upwards [MX54.original54 (b:=b) L A R ls p hb hd φ flat,normalized55 hb b]
    with H ht hp
  obtain ⟨hw,he⟩ := ht
  intro X hx hX mask bad inst hm
  apply (he X hx hX mask bad hm).trans
  have ha := (abs_le.mp (hp X hx hX hw)).2
  unfold cost55
  linarith only [ha]


end MX55
