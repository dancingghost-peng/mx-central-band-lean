import Amount53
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

theorem price_difference (b : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ hw : 0 < width H,
      ∀ D, 400 ≤ D → |priceRest H hw X (moduli_gt H X b) D -
        price53 H hw X (moduli_gt H X b)| ≤ (H:ℝ)/(logScale H)^20 := by
  filter_upwards [room53,small b] with H a hsm
  intro X _ hX hw D hd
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
  have hm : ∀ q ∈ moduli H X b, Thin H b q := fun _ h => (mem_filter.mp h).2.1
  obtain ⟨f⟩ := frame hsm hm (moduli_gt H X b) hi hd'
  exact outer53 f a hX hw (moduli_gt H X b) hd t

open scoped Topology
def expense (base : ℝ) (H : ℕ) := (36/base)/(logScale H)^18
theorem expense_zero (base : ℝ) : Tendsto (expense base) atTop (𝓝 0) := by
  have h : Tendsto logScale atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 18 ≠ 0)).comp h)

theorem scaling {x y base : ℝ} (hb : 0 < base) (hp : 0 < (H:ℝ))
    (hl : 0 < logScale H) (hd : |x-y| ≤ (H:ℝ)/(logScale H)^20) :
    |36*x*(logScale H)^2/(base*H) - 36*y*(logScale H)^2/(base*H)| ≤ expense base H := by
  rw [←sub_div,←sub_mul,←mul_sub,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<36),
    abs_of_nonneg (sq_nonneg (logScale H)),abs_of_pos (by positivity : 0 < base*H)]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (by norm_num)) (sq_nonneg _)) (by positivity : 0 ≤ base*H)).trans
  unfold expense
  exact le_of_eq (by field_simp)

theorem normalized53 {base : ℝ} (hb : 0 < base) (b : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ hw : 0 < width H,
      ∀ D, 400 ≤ D →
      |36*priceRest H hw X (moduli_gt H X b) D*(logScale H)^2/(base*H) -
        36*price53 H hw X (moduli_gt H X b)*(logScale H)^2/(base*H)| ≤ expense base H := by
  filter_upwards [MX53.price_difference b,room53] with H p a
  intro X hx hX hw D hd
  have hh := a.big
  exact MX53.scaling hb (by exact_mod_cast (show 0 < H by omega)) a.pos (p X hx hX hw D hd)
end MX53
