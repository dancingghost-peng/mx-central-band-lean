import Actual52
import Ratio52
import Decay52
open Finset Filter
noncomputable section
namespace MX52
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}

variable {m : ℕ}
def Ready (H m : ℕ) : Prop := Tight H ∧ Gap H ∧ order ≤ m ∧
  ∃ C : ℝ, 0 ≤ C ∧ C*Z ≤ H ∧ ∀ (p : Test) {L Q : ℝ}, 1 ≤ L → 0 < Q →
    MX51.Data p L Q → derivMass p (m+2) ≤ C*Q*(Q⁻¹^(m+2)*L^(m+2))

theorem ready (hm : order ≤ m) : ∀ᶠ H in atTop, Ready H m := by
  obtain ⟨C,hc,he⟩ := line_mass (m+2)
  filter_upwards [tight_eventually,gap_eventually,eventually_ge_atTop ⌈C*Z⌉₊] with H ht hg hh
  exact ⟨ht,hg,hm,C,hc,(Nat.le_ceil _).trans (by exact_mod_cast hh),he⟩

theorem physical_tail (f : Frame H i d) (hi : i ∈ indices H) (hu : Ready H m)
    (a : Tile H i X R (firstCut H i d) j v r e) (hx : H ≤ X) (hX : X < 2*H)
    (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n)
    {l k : ℕ} (hl : l ∈ dets (firstCut H i d) j v e) (hk : k ∈ ks H i r) :
    (a.track d).tail (nextCut H i d j v) m l k ≤ loss H := by
  have hJ : Joint H i X R j v r := ⟨a.left,a.right,a.div,a.far,a.small⟩
  have hp := (mem_filter.mp (picks hl).1).1
  have hd := actual f hi hu.1 hJ hX hr hk hp
  have hq : (1:ℝ) ≤ (Qs d).n := by exact_mod_cast (Qs d).pos
  have hc : (0:ℝ) < (k*j*v:ℕ) := by have := (MX50.span hk).1.1;have := a.positive; rw [Nat.mul_assoc];positivity
  have ht : ((k*j*v:ℕ):ℝ) ≤ (H:ℝ)^8 := by exact_mod_cast (MX51.ceiling_le f hJ hk).2
  have hh := f.full hi hx hX a.toPair hr
  have hg := ratio a.toPair hh hu.2.1 hk
  obtain ⟨_,_,hm,C,hC,hz,he⟩ := hu
  have hm' := he _ (one_osc f) (zero_lt_one.trans_le hq) hd
  have ho : osc H ≤ (H:ℝ) := by
    unfold osc
    exact (Real.rpow_le_rpow_of_exponent_le f.h.le (by unfold θ β;norm_num : θ ≤ 1)).trans
      (rpow_one _).le
  have h₁ : 0 ≤ osc H := zero_le_one.trans (one_osc f)
  have h₂ : 0 ≤ Z := Z_nonneg
  have h₃ : ((Qs d).n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  apply (telescope _ m hc (by positivity : 0 < (2:ℝ)^nextCut H i d j v) hm').trans
  apply le_trans _ (price_power hm f.h)
  gcongr ?_ * ?_^2 * ?_ * ?_^2 * ?_^m

end MX52
