import Jets51
open Finset Filter
noncomputable section
namespace MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50


open MeasureTheory
def Data (p : Test) (L Q : ℝ) : Prop :=
  (∀ y, p.f y ≠ 0 → y ∈ Set.Icc 0 (5*Q)) ∧
  (p.f = 0 ∨ ∃ a ∈ Metric.closedBall (0:Param) 16, ∀ y, p.f y = pulse L (a,y/Q))

theorem scaled (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Test) {L Q : ℝ}, 1 ≤ L → 0 < Q →
    Data p L Q → ∀ y ∈ Set.Icc (0:ℝ) (5*Q),
      ‖iteratedDeriv n p.f y‖ ≤ Q⁻¹^n * (C*L^n) := by
  obtain ⟨C,hc,h⟩ := jets.2 n
  refine ⟨C,hc,?_⟩
  intro p L Q hl hq he y hy
  have hL : 0 < L := by linarith
  rcases he.2 with hz|⟨a,ha,hm⟩
  · rw [hz,iteratedDeriv_const_zero,norm_zero]; positivity
  let g (t : ℝ) := pulse L (a,t)
  have hg : ContDiff ℝ ∞ g := (jets.1 L).comp (contDiff_const.prodMk contDiff_id)
  have hf : p.f = fun y => g (Q⁻¹*y) := by
    funext t; rw [hm,div_eq_inv_mul]
  have hx : (a,Q⁻¹*y) ∈ arena := by
    obtain ⟨h₁,h₂⟩ := hy
    refine ⟨ha,?_,?_⟩
    · exact mul_nonneg (by positivity) h₁
    · rw [←div_eq_inv_mul,div_le_iff₀ hq]; exact h₂
  rw [hf,iteratedDeriv_comp_const_smul (hg.of_le (by exact WithTop.coe_le_coe.mpr le_top)),
    norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ Q⁻¹^n),←norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact mul_le_mul_of_nonneg_left ((restrict_deriv (jets.1 L) a _ n).trans
    (h L hl _ hx)) (by positivity)

theorem mass2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Test) {L Q : ℝ}, 1 ≤ L → 0 < Q →
    Data p L Q → derivMass p 2 ≤ C*L^2/Q := by
  obtain ⟨C,hc,h⟩ := scaled 2
  refine ⟨5*C,by positivity,?_⟩
  intro p L Q hl hq hp
  have hs : tsupport p.f ⊆ Set.Icc 0 (5*Q) := closure_minimal (fun _ hy => hp.1 _ hy) isClosed_Icc
  have he : ((Test.diff^[2]) p).f = iteratedDeriv 2 p.f := dn p 2
  rw [derivMass,he,←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Icc 0 (5*Q))
    (by intro y hy; rw [image_eq_zero_of_notMem_tsupport (fun he => hy (hs (dsupp p 2 he))),norm_zero])]
  have hh : ∀ y ∈ Set.Icc (0:ℝ) (5*Q), ‖‖iteratedDeriv 2 p.f y‖‖ ≤ Q⁻¹^2 * (C*L^2) :=
    fun y hy => by rw [norm_norm];exact h p hl hq hp y hy
  apply (le_abs_self _).trans
  rw [←Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hh).trans
  rw [Real.volume_real_Icc,sub_zero,max_eq_left (by positivity)]
  exact le_of_eq (by field_simp)

end MX51
