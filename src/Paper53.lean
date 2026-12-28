import Cap53
open Finset Filter
noncomputable section
namespace MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX50 MX52A
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}

theorem paper_bound (a : Room H) (hi : i ∈ indices H) :
    nearCap H i d ≤ 16*((M H i).n/((Qs d).n:ℝ))*((N H i).n:ℝ)^2/(logScale H)^370 := by
  have hl := a.pos
  have hq : 0 < ((Qs d).n:ℝ) := by exact_mod_cast (Qs d).pos
  have hn : ((N H i).n:ℝ) = (K H i).n*(J H i:ℝ) := by rw [← Nat.cast_mul];rfl
  have hv := scale_table hi
  rw [←hn] at hv
  unfold nearCap
  apply le_trans (b:=(16*((M H i).n*((N H i).n:ℝ)))*MX50.rate H i d/(logScale H)^370)
  · apply le_trans (b:=((H:ℝ)/(logScale H)^20)*MX50.rate H i d/(logScale H)^370)
    · exact le_of_eq (by field_simp)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (rpos ..)) (by positivity)
  unfold MX50.rate
  exact le_of_eq (by ring)

theorem actual_near (b : ℝ) :
    ∀ᶠ H in atTop, ∀ X, H ≤ X → X < 2*H → ∀ i ∈ indices H, ∀ d ∈ bands (moduli H X b),
      ∀ W : ℕ, ∀ hw : 0 < W, ∀ κ : Key, ∀ D, 400 ≤ D → ∀ R, R ≤ radius H i d D →
      ‖paired (cover H i hw X κ (moduli_gt H X b) d) (M H i).test X (fun q u v => near q R u v)‖ ≤
      16*((M H i).n/((Qs d).n:ℝ))*((N H i).n:ℝ)^2/(logScale H)^370 := by
  filter_upwards [room53,small b] with H a hsm
  intro X _ hX i hi d hd W hw κ D hD R hR
  have hm : ∀ q ∈ moduli H X b, Thin H b q := fun _ h => (mem_filter.mp h).2.1
  obtain ⟨f⟩ := frame hsm hm (moduli_gt H X b) hi hd
  exact (paired_le f hX hw κ (moduli_gt H X b) R).trans
    ((fee_le f a hD hR).trans (paper_bound a hi))
end MX53
