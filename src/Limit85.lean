import Exit85
open Finset Filter
noncomputable section
namespace MX85
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec
open MX83 (Positive83)
open MX54 (LS)
open MX55 (fixed size)
open scoped Topology

/-- A limit for the actual seventh row of Removed48 including the small conductor part,
    with no restriction on the other six large-prefix rows. -/
theorem row7_zero (B : ℝ) (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (sw : MX79.SW) (abl : Positive83)
    (X t : ℕ → ℕ) (hx : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H ∧ t H ≤ H/2) :
    Tendsto (fun H => MX48.cost (fixed H) (X H) (t H) (moduli H (X H) B) 7 *
      (logScale H)^2 / H) atTop (𝓝 0) := by
  have hl : Tendsto logScale atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hm : Tendsto (fun H => 1/(logScale H)^184) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 184 ≠ 0)).comp hl)
  have hz := (saving_infty.const_div_atTop (7:ℝ)).add hm
  rw [zero_add] at hz
  refine squeeze_zero' (Eventually.of_forall fun H => ?_) ?_ hz
  · apply div_nonneg (mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)
  filter_upwards [raw_seven B L A R ls sw abl,hx,MX53.room53] with H h a hr
  have hp := hr.pos
  have hu : 0 < H := by have := hr.big;omega
  have hs : 0 < saving H := by unfold saving;positivity
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h a.1 a.2.1 a.2.2) (sq_nonneg _)) (Nat.cast_nonneg H)).trans
  unfold size
  exact le_of_eq (by field_simp)

/-- No averaging over X. If the original does not decay, the explicit six-row
    majorant has positive mass infinitely often along that very same sequence. -/
theorem failure85 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (sw : MX79.SW) (abl : Positive83)
    {base b η : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2)
    (X : ℕ → ℕ) (hx : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (hm : ∀ H q, |mask H q| ≤ 1) :
    ¬ Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) →
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ H in atTop, c ≤ scaled base b H (X H) := by
  intro hn
  by_contra! h
  apply hn
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε/2 := by positivity
  have hc : ∀ᶠ H in atTop, scaled base b H (X H) < ε/2 := by
    simpa only [not_frequently,not_le] using h (ε/2) he'
  filter_upwards [exit85 (b:=b) L A R ls sw abl hb hd φ flat,hx,hc,
    (remainder_zero base).eventually (gt_mem_nhds he')] with H ha hx' h₁ h₂
  rw [Real.dist_eq,sub_zero]
  apply (ha _ hx'.1 hx'.2 _ (bad H) (hm H)).trans_lt
  linarith only [h₁,h₂]

end MX85
