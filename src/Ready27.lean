import Width27
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

namespace Spec
open Set

variable {H : ℕ} {η C D R : ℝ}
structure Fit (p : Test) (H : ℕ) (η D R : ℝ) : Prop where
  nonneg : 0 ≤ R
  size : R ≤ (H:ℝ)^16
  hyp : ∀ x ∈ tsupport p.f, Real.exp (-2*x) ≤ D*R
  max : ∀ x ∈ tsupport p.f, 4*π*Real.exp x ≤ slack η H

theorem flat (p q : Test) (c : ℝ) (h : ∀ x, p.f x = q.f (x+c)) :
    derivFee p = derivFee q := by
  unfold derivFee start
  congr 1
  apply sum_congr rfl
  intro i _
  rw [normD,normD,show p.f = fun x => q.f (x+c) by funext x; exact h x,
    iteratedDeriv_comp_add_const]
  exact integral_add_right_eq_self (fun x => ‖iteratedDeriv i q.f x‖) c

theorem prepared (he : 0 < η) (_hC : 0 ≤ C) (hD : 1 ≤ D) (q : Test) :
    ∀ᶠ H : ℕ in atTop, ∀ {p : Test} {R : ℝ}, Fit p H η D R →
      (∃ c, ∀ x, p.f x = q.f (x+c)) →
      Window p (abscissa (delta η)) C (slack η H) (spread η 0 H) (1+R^(7/64:ℝ)) := by
  have h := (tendsto_rpow_atTop (by positivity : 0 < η/1200)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ready he (le_refl 0) (derivFee q),
    h.eventually (eventually_ge_atTop (20480*C*lineFee*D))] with H hH hd
  intro p R f hp
  obtain ⟨c,hc⟩ := hp
  have hf : 0 ≤ R := f.nonneg
  have hd' : 20480*C*lineFee*D ≤ (H:ℝ)^(η/1200) := hd
  have t : 0 < (H:ℝ) := lt_of_lt_of_le zero_lt_one hH.1
  refine ⟨ab_le (delta_pos he) (min_le_left ..), (flat _ _ c hc).le.trans hH.2.1,?_,?_⟩
  · simpa [spread] using f.max
  · have h0 : 0 < D := by linarith
    refine ⟨D*(1+R^(7/64:ℝ))*(H:ℝ)^(η/1200),by positivity,
        fun x hx => window_cost he hH.1 hD hf f.size (f.hyp x hx),?_⟩
    have e : slack η H = (H:ℝ)^(η/1200)*(H:ℝ)^(η/1200) := by
      rw [slack,← Real.rpow_add t];congr 1;ring
    rw [e]
    have hpay := mul_le_mul_of_nonneg_right hd'
      (show 0 ≤ (1+R^(7/64:ℝ))*(H:ℝ)^(η/1200) by positivity)
    apply le_trans (le_of_eq _) (hpay.trans (le_of_eq _)) <;> ring

end Spec

end Estimate
end MX19
