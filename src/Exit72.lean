import Signed72
open Finset Filter
noncomputable section
namespace MX72
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX54 (LS)
open scoped Topology

theorem to65 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (sw : MX69.SiegelWalfisz) {b C : ℝ} (hi : clean72 b C) :
    MX65.bandInput b (C+1+1) :=
  (reduce72 L A R ls sw b (C+1)).2 ((reduceClean sw b C).2 hi)

/-- Conditional limit. The remaining signed row and the other six estimates are explicit in hi. -/
theorem exit72 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (sw : MX69.SiegelWalfisz)
    {base b η C : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2)
    (hc : 0 ≤ C) (hi : clean72 b C)
    (X : ℕ → ℕ) (hx : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (hm : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  exact MX65.exit65 L A R ls (MX69.old_intervals sw) hb hd φ flat
    (show 0 ≤ C+1+1 by positivity) (to65 L A R ls sw hi) X hx mask bad hm
end MX72
