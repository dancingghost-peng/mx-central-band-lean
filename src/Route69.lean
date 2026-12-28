import SW69
open Finset Filter
noncomputable section
namespace MX69
open MX MX66G MX66J
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open DirichletCharacter
open MX54 (Ch prim LS)

open MX66 (poly bandPrimes)
theorem first69 (ls : LS) (sw : SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X d : ℕ} {e : MX48.Ax} {u : Bool},
    Frame H (box e u) d → H ≤ X → X < 2*H → ∀ a a' : Four,
    ∀ (T : Finset ℕ) (b : ℕ → ℝ), (∀ m ∈ T, (box e u).m.n ≤ m ∧ m ≤ 4*(box e u).m.n) →
    ∀ {Q : Finset ℕ}, (∀ q ∈ Q, 1 < q) → (∀ q ∈ Q, X.Coprime q) →
    let i := box e u
    let C := poly H 1200
    let S := MX48.band Q d
    let F := legs H X e a a' u
    (∑ q ∈ S, |row F X q T b|)^2 ≤
      S.card * (∑ m ∈ T, b m^2) * (40*Real.log C) *
        (allowance H i d + (collect H X d i F off + collect H X d i F correction).re) := by
  filter_upwards [bridge69 ls (localAP sw),MX66.poly_range 1200] with H h hl
  intro X d e u f hx hu a a' T b hT Q hq hX i C S F
  have ht := h f hx hu a a' T b hT hq hX
  have he : remainder H X d i F = collect H X d i F off + collect H X d i F correction :=
    decompose f hl.2 a a' X
  rw [← he]
  exact ht

open MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX50 MX53 MX54 MX55 MX65 Real
open scoped Topology
/-- Unifying the classical prime-distribution input. The seven-row condition
remains explicit. This is intentionally separate from first69. -/
theorem conditional69 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (sw : SiegelWalfisz)
    {base b η C : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2)
    (hc : 0 ≤ C) (hi : bandInput b C)
    (X : ℕ → ℕ) (hx : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (hm : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (MX.coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  exact MX65.exit65 L A R ls (old_intervals sw) hb hd φ flat hc hi X hx mask bad hm
end MX69
