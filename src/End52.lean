import Price52
open Finset Filter
noncomputable section
namespace MX52
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

open scoped Topology
def expense (base : ℝ) (H : ℕ) := 36/base * (H:ℝ)^(-(409997/10000:ℝ))
theorem expense_zero (base : ℝ) : Tendsto (expense base) atTop (𝓝 0) := by
  unfold expense
  simpa only [mul_zero,Function.comp_def] using
    (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<409997/10000)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (36/base))
theorem scaling52 {x y base : ℝ} (hb : 0 < base) (hp : 0 < (H:ℝ))
    (hl : (logScale H)^2 ≤ T H) (hd : |x-y| ≤ (H:ℝ)^(-399998/10000:ℝ)) :
    |36*x*(logScale H)^2/(base*H) - 36*y*(logScale H)^2/(base*H)| ≤ expense base H := by
  rw [←sub_div,←sub_mul,←mul_sub,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<36),
    abs_of_nonneg (sq_nonneg (logScale H)),abs_of_pos (by positivity : 0 < base*H)]
  apply (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num))
    hl (sq_nonneg _) (by positivity)) (by positivity : 0 ≤ base*H)).trans
  apply le_of_eq
  rw [T,expense,mul_assoc,←rpow_add hp,show (-399998/10000+1/10000:ℝ) = 1+ -(409997/10000) by norm_num,
    rpow_add hp,rpow_one]
  field_simp

theorem normalized52 {m₂ : ℕ} (hm₂ : order ≤ m₂) {base : ℝ} (hb : 0 < base) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ W : ℕ, ∀ hw : 0 < W, (W:ℝ) ≤ T H →
      ∀ D m₁, |36*MX51.price51 H hw X (moduli_gt H X B) D m₁ m₂*(logScale H)^2/(base*H) -
        36*price52 H hw X (moduli_gt H X B) D m₁*(logScale H)^2/(base*H)| ≤ expense base H := by
  filter_upwards [price_difference B hm₂,MX50.log_le,eventually_ge_atTop 1] with H p h he
  intro X hx hX W hw hw' D m₁
  exact scaling52 hb (by exact_mod_cast (show 0 < H from he)) h.2.2.1 (p X hx hX W hw hw' D m₁)


theorem costs_zero (base : ℝ) :
    Tendsto (fun H : ℕ => error base H + MX51.expense base H + expense base H) atTop (𝓝 0) := by
  simpa only [zero_add] using (MX51.costs_zero base).add (expense_zero base)

theorem original52 (L : Foundations43) (A : Arithmetic47) (R : References42)
    {base B η : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2) (D : ℕ) :
    ∀ᶠ H in atTop, ∃ hw : 0 < width H, ∀ X, H ≤ X → X < 2*H → ∀ m₁,
      ∀ (mask : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |mask q| ≤ 1) →
      |original H X (moduli H X B) (coeff mask bad) (singular base X) φ| ≤
        36*price52 H hw X (moduli_gt H X B) D m₁*(logScale H)^2/(base*H) + (error base H + MX51.expense base H + expense base H) := by
  filter_upwards [MX51.original51 (B:=B) L A R hb hd φ flat D,normalized52 (m₂:=order) le_rfl hb B,
      MX50.log_le] with H ht hp hg
  obtain ⟨hw,he⟩ := ht
  refine ⟨hw,?_⟩
  intro X hx hX m₁ mask bad inst hm
  apply (he X hx hX m₁ order mask bad hm).trans
  have ha := (abs_le.mp (hp X hx hX _ hw hg.2.1 D m₁)).2
  linarith only [ha]
end MX52
