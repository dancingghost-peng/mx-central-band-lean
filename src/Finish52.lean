import Far52
open Finset Filter
noncomputable section
namespace MX52A
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50 MX52

open scoped Topology
def farCost (base : ℝ) (H : ℕ) := 36/base * (H:ℝ)^(-(7/10000:ℝ))
theorem farCost_zero (base : ℝ) : Tendsto (farCost base) atTop (𝓝 0) := by
  unfold farCost
  simpa only [mul_zero,Function.comp_def] using
    (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/10000)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (36/base))
theorem scaleFar {H : ℕ} {x y base : ℝ} (hb : 0 < base) (hp : 0 < (H:ℝ))
    (hl : (logScale H)^2 ≤ T H) (hd : |x-y| ≤ (H:ℝ)^(9992/10000:ℝ)) :
    |36*x*(logScale H)^2/(base*H) - 36*y*(logScale H)^2/(base*H)| ≤ farCost base H := by
  rw [←sub_div,←sub_mul,←mul_sub,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<36),
    abs_of_nonneg (sq_nonneg (logScale H)),abs_of_pos (by positivity : 0 < base*H)]
  apply (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num))
    hl (sq_nonneg _) (by positivity)) (by positivity : 0 ≤ base*H)).trans
  apply le_of_eq
  rw [T,farCost,mul_assoc,←rpow_add hp,show (9992/10000+1/10000:ℝ) = 1+ -(7/10000) by norm_num,
    rpow_add hp,rpow_one]
  field_simp

theorem normalizedFar {m₂ : ℕ} (hm₂ : MX52.order ≤ m₂) {base : ℝ} (hb : 0 < base) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ W : ℕ, ∀ hw : 0 < W, (W:ℝ) ≤ T H →
      ∀ D, |36*price52 H hw X (moduli_gt H X B) D m₂*(logScale H)^2/(base*H) -
        36*priceRest H hw X (moduli_gt H X B) D*(logScale H)^2/(base*H)| ≤ farCost base H := by
  filter_upwards [rest_diff B hm₂,MX50.log_le,eventually_ge_atTop 1] with H p h he
  intro X hx hX W hw hw' D
  exact scaleFar hb (by exact_mod_cast (show 0 < H from he)) h.2.2.1 (p X hx hX W hw hw' D)


theorem all_zero (base : ℝ) :
    Tendsto (fun H : ℕ => error base H + MX51.expense base H + MX52.expense base H + farCost base H) atTop (𝓝 0) := by
  simpa only [zero_add] using (MX52.costs_zero base).add (farCost_zero base)

theorem original_rest (L : Foundations43) (A : Arithmetic47) (R : References42)
    {base B η : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2) (D : ℕ) :
    ∀ᶠ H in atTop, ∃ hw : 0 < width H, ∀ X, H ≤ X → X < 2*H →
      ∀ (mask : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |mask q| ≤ 1) →
      |original H X (moduli H X B) (coeff mask bad) (singular base X) φ| ≤
        36*priceRest H hw X (moduli_gt H X B) D*(logScale H)^2/(base*H) + (error base H + MX51.expense base H + MX52.expense base H + farCost base H) := by
  filter_upwards [MX52.original52 (B:=B) L A R hb hd φ flat D,normalizedFar (m₂:=MX52.order) le_rfl hb B,
      MX50.log_le] with H ht hp hg
  obtain ⟨hw,he⟩ := ht
  refine ⟨hw,?_⟩
  intro X hx hX mask bad inst hm
  apply (he X hx hX MX52.order mask bad hm).trans
  have ha := (abs_le.mp (hp X hx hX _ hw hg.2.1 D)).2
  linarith only [ha]

end MX52A
