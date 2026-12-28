import Price50
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}


open MX19.Estimate.Spec
open scoped Topology
def error (base : ℝ) (H : ℕ) := 36/base * (H:ℝ)^(-(27/10000:ℝ))
theorem vanish (base : ℝ) : Tendsto (error base) atTop (𝓝 0) := by
  unfold error
  simpa only [mul_zero,Function.comp_def] using
    (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<27/10000)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (36/base))
theorem normalize {x y base : ℝ} (hb : 0 < base) (hp : 0 < (H:ℝ))
    (hl : (logScale H)^2 ≤ T H) (hd : |x-y| ≤ (H:ℝ)^(9972/10000:ℝ)) :
    |36*x*(logScale H)^2/(base*H) - 36*y*(logScale H)^2/(base*H)| ≤ error base H := by
  rw [←sub_div,←sub_mul,←mul_sub,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<36),
    abs_of_nonneg (sq_nonneg (logScale H)),abs_of_pos (by positivity : 0 < base*H)]
  apply (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num))
    hl (sq_nonneg _) (by positivity)) (by positivity : 0 ≤ base*H)).trans
  apply le_of_eq
  rw [T,error,mul_assoc,←rpow_add hp,show (9972/10000+1/10000:ℝ) = 1+ -(27/10000) by norm_num,
    rpow_add hp,rpow_one]
  field_simp

theorem normalized_diff (diag : Bool) {base : ℝ} (hb : 0 < base) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ W : ℕ, ∀ hw : 0 < W, (W:ℝ) ≤ T H →
      ∀ D m₁ m₂, |36*totalPrice H hw X (moduli_gt H X B) D m₁ m₂*(logScale H)^2/(base*H) -
        36*priceR diag H hw X (moduli_gt H X B) D m₁ m₂*(logScale H)^2/(base*H)| ≤ error base H := by
  filter_upwards [price_diff diag B,MX50.log_le,eventually_ge_atTop 1] with H p h he
  intro X hx hX W hw hw' D m₁ m₂
  exact normalize hb (by exact_mod_cast (show 0 < H from he)) h.2.2.1 (p X hx hX W hw hw' D m₁ m₂)

theorem original_reduced (diag : Bool) (L : Foundations43) (A : Arithmetic47) (R : References42)
    {base B η : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2) (D : ℕ) :
    ∀ᶠ H in atTop, ∃ hw : 0 < width H, ∀ X, H ≤ X → X < 2*H → ∀ m₁ m₂,
      ∀ (mask : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |mask q| ≤ 1) →
      |original H X (moduli H X B) (coeff mask bad) (singular base X) φ| ≤
        36*priceR diag H hw X (moduli_gt H X B) D m₁ m₂*(logScale H)^2/(base*H) + error base H := by
  filter_upwards [MX49.original_spectral (B:=B) L A R hb hd φ flat D,normalized_diff diag hb B,
      MX50.log_le] with H ht hp hg
  refine ⟨hg.1,?_⟩
  intro X hx hX m₁ m₂ mask bad inst hm
  apply (ht X hx hX _ hg.1 m₁ m₂ mask bad hm).trans
  have ha := (abs_le.mp (hp X hx hX _ hg.1 hg.2.1 D m₁ m₂)).2
  rw [add_comm]
  exact sub_le_iff_le_add.mp ha

end MX50
