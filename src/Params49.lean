import Form49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Real MeasureTheory FourierTransform MX19.Estimate
open scoped FourierTransform SchwartzMap

theorem vec_bound {t Δ a b u w B D E F : ℝ} (neg : Bool)
    (h₀ : |t| ≤ 16) (h₁ : |Δ| ≤ 16) (h₂ : |a| ≤ 16) (h₃ : |b| ≤ 16)
    (h₄ : |u| ≤ 16) (h₅ : |w| ≤ 16) (h₆ : |B| ≤ 16) (h₇ : |D| ≤ 16)
    (h₈ : |E| ≤ 16) (h₉ : |F| ≤ 16) :
    vec t Δ a b u w B D E F neg ∈ fixed.pars := by
  change _ ∈ Metric.closedBall (0 : V) 16
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i <;> simp [vec,Real.norm_eq_abs] <;> first | assumption | (split <;> norm_num)
theorem params {K j v N Q r Y L M h h' X y U J : ℝ} (neg : Bool)
    (hk : 0 < K) (hj : 0 < J) (hv : J ≤ v) (hu : J ≤ j) (hq : 0 < Q)
    (hn : 0 < N) (hm : 0 < M) (hx : 0 < X) (hy : 0 < Y) (hl : 0 < L) (hr : 0 < |r|)
    (ha : K*j ≤ 2*N) (hb : |r| *Q ≤ 8*N) (hf : |h| ≤ U) (hg : |h'| ≤ U)
    (hz : |y| ≤ 5*Q) (hs : |(K*j-K*v)/r/Q| ≤ 16)
    (h₁ : M*U ≤ L*Q) (h₂ : U*X ≤ L*(K*J)*Q)
    (h₃ : Q*Y ≤ L*(K*(j*v))) (h₄ : Y ≤ L*(|r| *J)) :
    coeffs K j v N Q r Y L M h h' X y neg ∈ fixed.pars := by
  have hj' := hj.trans_le hu
  have hv' := hj.trans_le hv
  have hh (f : ℝ) (hw : |f| ≤ U) : |M*f/Q/L| ≤ 16 := by
    rw [abs_div,abs_div,abs_mul,abs_of_pos hm,abs_of_pos hq,abs_of_pos hl,
      div_le_iff₀ hl,div_le_iff₀ hq]
    linarith [mul_le_mul_of_nonneg_left hw hm.le,mul_pos hl hq]
  have hp (f c : ℝ) (hw : |f| ≤ U) (hc : J ≤ c) : |f*X/Q/(K*c)/L| ≤ 16 := by
    have ht := hj.trans_le hc
    rw [abs_div,abs_div,abs_div,abs_mul,abs_of_pos hx,abs_of_pos hq,abs_of_pos hl,
      abs_of_pos (mul_pos hk ht),div_le_iff₀ hl,div_le_iff₀ (mul_pos hk ht),div_le_iff₀ hq]
    calc
      _ ≤ U*X := by gcongr
      _ ≤ _ := h₂.trans (by gcongr; linarith)
  refine vec_bound neg ?_ hs ?_ ?_ (hh h hf) (hh h' hg) (hp h j hf hu) (hp h' v hg hv) ?_ ?_
  · rw [abs_div,abs_of_pos hq,div_le_iff₀ hq]; linarith
  · rw [abs_of_pos (by positivity : 0 < K*j/N),div_le_iff₀ hn]; linarith
  · rw [abs_div,abs_mul,abs_of_pos hq,abs_of_pos hn,div_le_iff₀ hn]; linarith
  · have hc : 0 < K*(j*v) := by positivity
    rw [abs_div,abs_div,abs_mul,abs_of_pos hy,abs_of_pos hc,abs_of_pos hl,div_le_iff₀ hl,
      div_le_iff₀ hc]
    linarith [mul_le_mul_of_nonneg_right hz hy.le,mul_pos hl hc]
  · rw [abs_div,abs_div,abs_mul,abs_of_pos hy,abs_of_pos hv',abs_of_pos hl,div_le_iff₀ hl,
      div_le_iff₀ (mul_pos hr hv')]
    apply h₄.trans
    gcongr
    linarith
end MX49
