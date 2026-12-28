import Integral48
open Finset
noncomputable section
namespace MX48
open MX MX19
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

open MeasureTheory Filter
open MX18 MX19.Estimate MX19.Estimate.Spec
open scoped ENNReal
def δ : ℝ := 1/500000
structure Data (H : ℕ) (b : Strip23) (g mother q₀ : Test) (D₀ z : ℝ) where
  J : ℝ
  B₀ : ℝ
  F₀ : ℝ
  Z : ℝ
  K₀ : ℝ
  size : Sizes b.D H b.P b.r.natAbs J B₀ F₀ b.Y Z z δ
  hx : (b.X:ℝ) ≤ 2*H
  hj : 0 < J
  hJ : J^2 ≤ 2*b.P
  hr : (K₀*b.P)^2/b.X ≤ (H:ℝ)^(δ/3)*(B₀*F₀)
  cut : ℝ → ℂ
  geo : ∀ s ∈ b.levels, Geometry b.X b.P s b.r.natAbs H b.D b.S b.Y Z g
  loc : ∀ s ∈ b.levels, ∀ d ∈ b.D, ∀ u ∈ b.S,
    Localisation (s*b.P) (b.X*d) u b.φ cut
  shift : ∃ c : ℝ, ∀ u, b.φ.f u = mother.f (u+c)
  dual : b.V.dual = g
  sign : b.sgn=1 ∨ b.sgn= -1
  p : Test
  fit : Fit p H (δ/3) D₀ (((K₀*b.P)^2/b.X)/(Z*b.Y))
  tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c)
  raw : ∀ x, cut (Real.exp x) = p.f x
  small : b.r.natAbs ≤ H^16
variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I]
structure Samples (H : ℕ) (b : Strip23) (f : Profile I) (Q : ℝ) where
  T : Set ℝ
  hm : MeasurableSet T
  hf : volume T ≠ ⊤
  hl : volume.real T ≤ Q*(H:ℝ)^δ
  hc : ∀ y, b.Active y → y ∈ T
  L : ℝ
  pos : 1 ≤ L
  lim : L ≤ (H:ℝ)^δ
  sample : ∀ y, b.Active y → ∀ i ∈ insert 0 b.D, f.Sample L (b.F y i)
theorem rate {h Q z : ℝ} (hh : 1 ≤ h) (hq : 0 ≤ Q) :
    let U := h^δ
    Q*U * (U * (U*(12*h^(z-61/6400+6*δ)) * (U*U^227*U))) ≤ 12*Q*h^(z-1/125) := by
  intro U
  have hh' : 0 < h := by linarith
  calc
    _ = 12*Q*(U^232 * h^(z-61/6400+6*δ)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold U
      rw [← Real.rpow_mul_natCast hh'.le,← Real.rpow_add hh']
      apply Real.rpow_le_rpow_of_exponent_le hh
      unfold δ
      push_cast
      linarith
set_option maxRecDepth 18000 in
theorem block48 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (mother g q₀ : Test) (D₀ : ℝ) (hD : 1 ≤ D₀) (f : Profile I) :
    ∀ᶠ H : ℕ in atTop, ∀ (b : Strip23) (z Q : ℝ),
    Data H b g mother q₀ D₀ z → Samples H b f Q → 0 ≤ Q →
      ‖b.block‖ ≤ 12*Q*(H:ℝ)^(z-1/125) := by
  have he : 0 < δ := by unfold δ; norm_num
  obtain ⟨C,hC,hf⟩ := f.physical_bound 227
  have ht := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [joint_eight48 L A R he mother g D₀ hD q₀,soft_eventually he,
    ht.eventually (eventually_ge_atTop C), ht.eventually (eventually_ge_atTop (∫ w : Plane, snow w)),
    eventually_ge_atTop 1] with H hj hτ h₁ h₂ hh
  intro b z Q a r hq
  have hh' : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  let U := (H:ℝ)^δ
  have hu : 0 ≤ U := by unfold U; positivity
  change C ≤ U at h₁
  change (∫ w : Plane, snow w) ≤ U at h₂
  have hs : RealBlock.count b ≤ U :=
    (level_count b).trans ((hτ.2.2.2 _ a.small).trans (half_le_self hu))
  have hp (y : ℝ) (hy : b.Active y) : physical b.D (b.F y) 227 ≤ U*U^227 := by
    exact (hf r.L r.pos _ _ (r.sample y hy)).trans
      (mul_le_mul h₁ (pow_le_pow_left₀ (zero_le_one.trans r.pos) r.lim _) (by have := r.pos; positivity) hu)
  apply le_trans _ (rate hh' hq)
  apply strip48 b (by positivity) hu (by positivity) hu h₂ hs r.T r.hm r.hf r.hl r.hc hp
  intro s hs' y _ w
  let F := b.F y
  have h := hj (unitCol F (physical b.D F (224+3)) 224 w) (-residueNum b.r b.a) a.cut
    a.hx a.hj a.hJ a.size.hn a.hr (a.geo s hs') (norm_col b.D F 224 w) (a.loc s hs')
    a.shift a.sign a.p a.fit a.tr a.raw w
  unfold atom23 Strip23.A
  rw [a.dual]
  apply h.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (printed_bound hh' a.size) hu) (by positivity)
end MX48
