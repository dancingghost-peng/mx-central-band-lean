import End51
open Finset Filter
noncomputable section
namespace MX52
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50

open MX51 MeasureTheory
theorem line_mass (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Test) {L Q : ℝ}, 1 ≤ L → 0 < Q →
    Data p L Q → derivMass p n ≤ C*Q*(Q⁻¹^n*L^n) := by
  obtain ⟨C,hc,h⟩ := scaled n
  refine ⟨5*C,by positivity,?_⟩
  intro p L Q hl hq hp
  have hs : tsupport p.f ⊆ Set.Icc 0 (5*Q) := closure_minimal (fun _ hy => hp.1 _ hy) isClosed_Icc
  have he : ((Test.diff^[n]) p).f = iteratedDeriv n p.f := by
    have hi : (Test.diff^[n]) p = diffN p n := by
      clear h
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl
    rw [hi,dn]
  rw [derivMass,he,←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Icc 0 (5*Q))
    (by intro y hy; rw [image_eq_zero_of_notMem_tsupport (fun he => hy (hs (dsupp p n he))),norm_zero])]
  have hh : ∀ y ∈ Set.Icc (0:ℝ) (5*Q), ‖‖iteratedDeriv n p.f y‖‖ ≤ Q⁻¹^n * (C*L^n) :=
    fun y hy => by rw [norm_norm];exact h p hl hq hp y hy
  apply (le_abs_self _).trans
  rw [←Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hh).trans
  rw [Real.volume_real_Icc,sub_zero,max_eq_left (by positivity)]
  exact le_of_eq (by ring)


end MX52
