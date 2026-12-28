import End47
import End46
import End45
import End44
import End43
import Capture43
import End42
import Costs42
import Radial42
import PowerTest41
import Hidden35
import All25
import Literature25
import Special24
import Axis23
import Charts19
import HeckeSum19
import JoinPhase19
import Power19
import Moment18
import Frequency18
import Mix
import Dispersion
import Phase
import Tail
import Plateau

/-!
Conditional finite-to-asymptotic assembly. Existence of the two analytical
decompositions is an argument, not a theorem in this project.
-/
open Filter Finset
noncomputable section
namespace MX
set_option autoImplicit false

/-- There is one fixed table of ordered four-factor rows for every
(H,X). The cutoff t and each q are quantified AFTER choosing this table. -/
def AnalyticData (H X : ℕ) (Q : Finset ℕ) (C : ℝ) : Prop :=
  ∃ s : Support H, (∀ t, H/3 ≤ t → t ≤ H/2 → Nonempty (Removed s X t Q C)) ∧
    (∀ t, H/3 ≤ t → t ≤ H/2 → Nonempty (Partition s X t Q C))

theorem conditional_MX {base C B δ : ℝ} (hb : 0 < base) (hc : 0 ≤ C)
    (hd : 0 < δ) (φ : ℝ → ℝ) (flat : ∀ y, |y - 1/2| ≤ δ → φ y = 1/2)
    (Q : ℕ → ℕ → Finset ℕ)
    (input : ∀ᶠ H in atTop, ∀ X, Even X → H ≤ X → X < 2*H →
       (∀ q ∈ Q H X, Thin H B q) ∧ AnalyticData H X (Q H X) C)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H in atTop, ∀ X, Even X → H ≤ X → X < 2*H →
      ∀ (cut : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |cut q| ≤ 1) →
      |original H X (Q H X) (coeff cut bad) (singular base X) φ| < ε := by
  filter_upwards [input, eventually_ge_atTop 6, plateau_margin B hd,
    (saving_infty.const_div_atTop (36*C/base)).eventually (gt_mem_nhds he)]
    with H hs hH hm hlim
  intro X heven hx hx' cut bad inst hcut
  obtain ⟨thin,s,early,late⟩ := hs X heven hx hx'
  rw [plateau_eq hH hx hx' _ φ hd flat thin hm]
  exact lt_of_le_of_lt (central_bound hH hx hx' hb (singular_floor hb X) hc
    (assemble s early late) (fun q _ => coeff_bound cut bad hcut q)) hlim
end MX
