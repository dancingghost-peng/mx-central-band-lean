import Count59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
variable {H : ℕ} {Q K f z : ℝ}
def Grid.signed (g : Grid H Q K f z) := ∑ i ∈ g.I, g.w i*MX49.orient (g.d i).neg (g.d i).value

theorem signed59 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ {Q K f z : ℝ} (g : Grid H Q K f z),
      ‖g.signed‖ ≤ C*(H:ℝ)^(-save)*reference Q K ((H:ℝ)^z) := by
  obtain ⟨C,hc,ha⟩ := block_bound (by unfold eps;norm_num : 0 < eps)
  have hm := c_nn
  refine ⟨C*72*constant59,by positivity,?_⟩
  filter_upwards [ha,eventually_ge_atTop (1:ℕ)] with H h hH
  intro Q K f z g
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hp := zero_lt_one.trans_le hh
  have hk := g.hk
  have hq := g.hp
  let R := mainRate H eps ((H:ℝ)^eps) ((H:ℝ)^z) K Q ((H:ℝ)^eps*(H:ℝ)^f)
  have hr : 0 ≤ R := by unfold R mainRate; positivity
  have hb (i : ℕ) (hi : i ∈ g.I) : ‖g.w i*MX49.orient (g.d i).neg (g.d i).value‖ ≤ C*R := by
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (g.coeff _ hi)).trans
    have e (n : Bool) (v : ℂ) : ‖MX49.orient n v‖ = ‖v‖ := by cases n <;> simp [MX49.orient]
    rw [e]
    apply (h _).trans
    apply mul_le_mul_of_nonneg_left _ hc
    apply (price59 hH (g.lengths i hi)).trans
    have := g.small i hi
    unfold R mainRate
    gcongr
  unfold Grid.signed
  apply (norm_sum_le ..).trans
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right g.count hr).trans (normalize hh g.room hk hq g.axis)) hc).trans
  exact le_of_eq (by ring)

end MX59
