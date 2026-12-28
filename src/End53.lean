import Price53
open Finset Filter
noncomputable section
namespace MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX50 MX52A

open scoped Topology
open MX19.Estimate.Spec
def combined (base : ℝ) (H : ℕ) :=
  MX50.error base H + MX51.expense base H + MX52.expense base H + MX52A.farCost base H + expense base H

theorem combined_zero (base : ℝ) :
    Tendsto (combined base) atTop (𝓝 0) := by
  unfold combined
  simpa only [zero_add] using (MX52A.all_zero base).add (expense_zero base)

theorem original53 (L : Foundations43) (A : Arithmetic47) (R : References42)
    {base b η : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2) :
    ∀ᶠ H in atTop, ∃ hw : 0 < width H, ∀ X, H ≤ X → X < 2*H →
      ∀ (mask : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |mask q| ≤ 1) →
      |original H X (moduli H X b) (coeff mask bad) (singular base X) φ| ≤
        36*price53 H hw X (moduli_gt H X b)*(logScale H)^2/(base*H) + combined base H := by
  filter_upwards [MX52A.original_rest (B:=b) L A R hb hd φ flat 400,normalized53 hb b]
    with H ht hp
  obtain ⟨hw,he⟩ := ht
  refine ⟨hw,?_⟩
  intro X hx hX mask bad inst hm
  apply (he X hx hX mask bad hm).trans
  have ha := (abs_le.mp (hp X hx hX hw 400 le_rfl)).2
  unfold combined
  linarith only [ha]
end MX53
