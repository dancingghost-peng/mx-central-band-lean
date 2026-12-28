import Central
open Finset Filter
open scoped Topology
noncomputable section
namespace MX
set_option autoImplicit false

theorem saving_infty : Tendsto saving atTop atTop := by
  have hh : Tendsto (fun H : ℕ => 2*(H:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).comp
    (Real.tendsto_log_atTop.comp hh)

/-- Every allowed selection X(H) uses the same bound. No mean over the even numbers. -/
theorem central_tendsto
    (X : ℕ → ℕ) (Q : ℕ → Finset ℕ) (R w : ℕ → ℕ → ℝ) (S : ℕ → ℝ)
    {s C : ℝ} (hs : 0 < s) (hc : 0 ≤ C)
    (input : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H ∧ s ≤ S H ∧
      Estimates H (X H) (Q H) (R H) C ∧ ∀ q ∈ Q H, |w H q| ≤ 1) :
    Tendsto (fun H => central H (X H) (Q H) (w H) (S H)) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (saving_infty.const_div_atTop (36*C/s))
  filter_upwards [input,eventually_ge_atTop 6] with H h hH
  rw [sub_zero,Real.norm_eq_abs]
  exact central_bound hH h.1 h.2.1 hs h.2.2.1 hc h.2.2.2.1 h.2.2.2.2

def singular (base : ℝ) (X : ℕ) :=
  base * ∏ p ∈ X.primeFactors.filter (fun p => p > 2), ((p:ℝ)-1) / (p-2:ℝ)

theorem singular_floor {base : ℝ} (h : 0 < base) (X : ℕ) :
    base ≤ singular base X := by
  apply le_mul_of_one_le_right h.le
  apply Finset.one_le_prod
  intro p hp
  have h2 : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  rw [le_div_iff₀ (by linarith : 0 < (p:ℝ)-2)]
  linarith

/-- Uniform epsilon formulation. The extra restriction to even X occurs only
in the analytic input. P and U3 concern the same R throughout. -/
theorem uniform_mx {base C : ℝ} (hb : 0 < base) (hc : 0 ≤ C)
    (Q : ℕ → ℕ → Finset ℕ) (R : ℕ → ℕ → ℕ → ℝ)
    (input : ∀ᶠ H in atTop, ∀ X, Even X → H ≤ X → X < 2*H →
       Estimates H X (Q H X) (R H X) C)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H in atTop, ∀ X, Even X → H ≤ X → X < 2*H →
      ∀ (cut : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |cut q| ≤ 1) →
      |central H X (Q H X) (coeff cut bad) (singular base X)| < ε := by
  filter_upwards [input, eventually_ge_atTop 6,
    (saving_infty.const_div_atTop (36*C/base)).eventually (gt_mem_nhds he)]
    with H ht hH hlim
  intro X hX hx hx' cut bad inst hcut
  exact lt_of_le_of_lt (central_bound hH hx hx' hb (singular_floor hb X) hc
    (ht X hX hx hx') (fun q _ => coeff_bound cut bad hcut q)) hlim
end MX
