import Table54
import Interpolation54
import Exclude54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real

open MX52 MX52A MX19.Estimate.Spec
open scoped Topology

theorem contexts (w : Weil42) (b : ℝ) :
    ∀ᶠ H in atTop, ∀ X, H ≤ X → X < 2*H → ∀ i ∈ indices H, ∀ d ∈ bands (moduli H X b),
      Context H i d X := by
  have hic : ∀ᶠ H in atTop, Can H := interpolation
  filter_upwards [room53,small b,hic,MX50.divs,MX54.regular,MX52.tight_eventually,
    MX52A.prep (le_refl MX52.order)] with H a hsm hc hs hr ht hp
  intro X hx hX i hi d hd'
  have hm : ∀ q ∈ moduli H X b, Thin H b q := fun _ h => (mem_filter.mp h).2.1
  obtain ⟨f⟩ := frame hsm hm (moduli_gt H X b) hi hd'
  exact ⟨a,⟨f⟩,hi,hx,hX,hs,hr,ht,hc,w,hp⟩

theorem actual54 (ls : LS) (p : PrimeIntervals) (w : Weil42) (b : ℝ) :
    ∀ᶠ H in atTop, ∀ X, H ≤ X → X < 2*H → ∀ i ∈ indices H, ∀ d ∈ bands (moduli H X b),
      ∀ W : ℕ, ∀ hw : 0 < W, ∀ κ : Key,
      bill53 H i hw X κ (moduli_gt H X b) d ≤ nearCap H i d := by
  have he : ∀ᶠ H in atTop, PrimeSW H := exclude p
  filter_upwards [he,contexts w b] with H sw c
  intro X hx hX i hi d hd W hw κ
  exact pair_bill ls sw (c X hx hX i hi d hd) hw κ (moduli_gt H X b)

theorem price_difference (ls : LS) (p : PrimeIntervals) (w : Weil42) (b : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ hw : 0 < width H,
      |price53 H hw X (moduli_gt H X b) - price54 H hw X (moduli_gt H X b)| ≤
        (H:ℝ)/(logScale H)^20 := by
  have he : ∀ᶠ H in atTop, PrimeSW H := exclude p
  filter_upwards [room53,he,contexts w b] with H a sw c
  intro X hx hX hw
  have hp := a.pos
  apply prefix_diff _ _ _ (by positivity)
  intro t _
  apply max_diff
  have he : (H:ℝ)/(logScale H)^20 =
      (logScale H)^8*((logScale H)^2*((H:ℝ)/(logScale H)^30)) := by
    field_simp
  rw [he]
  apply sum_diff _ _ _ (by positivity) (counts a).1
  intro i hi
  apply sum_diff _ _ _ (by positivity) ((counts a).2 X b)
  intro d hd'
  exact outer54 ls sw (c X hx hX i hi d hd') hw (moduli_gt H X b) t

theorem normalized54 (ls : LS) (p : PrimeIntervals) (w : Weil42) {base : ℝ} (hb : 0 < base) (b : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ hw : 0 < width H,
      |36*price53 H hw X (moduli_gt H X b)*(logScale H)^2/(base*H) -
        36*price54 H hw X (moduli_gt H X b)*(logScale H)^2/(base*H)| ≤ MX53.expense base H := by
  filter_upwards [MX54.price_difference ls p w b,room53] with H g a
  intro X hx hX hw
  have hh := a.big
  exact MX53.scaling hb (by exact_mod_cast (show 0 < H by omega)) a.pos (g X hx hX hw)

def cost54 (base : ℝ) (H : ℕ) := MX53.combined base H + MX53.expense base H
theorem cost_zero (base : ℝ) : Tendsto (cost54 base) atTop (𝓝 0) := by
  simpa only [zero_add] using! (MX53.combined_zero base).add (MX53.expense_zero base)

theorem original54 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (p : PrimeIntervals)
    {base b η : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2) :
    ∀ᶠ H in atTop, ∃ hw : 0 < width H, ∀ X, H ≤ X → X < 2*H →
      ∀ (mask : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |mask q| ≤ 1) →
      |original H X (moduli H X b) (coeff mask bad) (singular base X) φ| ≤
        36*price54 H hw X (moduli_gt H X b)*(logScale H)^2/(base*H) + cost54 base H := by
  filter_upwards [MX53.original53 (b:=b) L A R hb hd φ flat,normalized54 ls p R.weil hb b]
    with H ht hp
  obtain ⟨hw,he⟩ := ht
  refine ⟨hw,?_⟩
  intro X hx hX mask bad inst hm
  apply (he X hx hX mask bad hm).trans
  have ha := (abs_le.mp (hp X hx hX hw)).2
  unfold cost54
  linarith only [ha]

end MX54
