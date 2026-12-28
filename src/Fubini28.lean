import Joint28
import Prod28
import Reflect28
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

theorem joint_cost {T : ℝ} (ht : 1 ≤ T) {s : ℂ} (hs : 0 < s.re) (hu : s.re < 1/3) :
    Integrable (Function.uncurry (joint T s)) ((volume.restrict (Set.Ioi 0)).prod volume) := by
  obtain ⟨C,_,h⟩ := piece_cost ht
  have hy : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict (Set.Ioi 0)).prod volume, 0 < z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  apply (Integrable.mul_prod (cost_int hs hu) (fading_int.const_mul C)).mono'
    (joint_meas _ _).aestronglyMeasurable
  filter_upwards [hy] with z hz
  obtain ⟨y,u⟩ := z
  change 0 < y at hz
  have ha : ‖bpair T y u‖ ≤ C*fading u*loss y := by
    have hn := h y hz (-u)
    rw [show fading (-u) = fading u by simp [fading]] at hn
    rw [bpair,norm_div,Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right ((norm_add_le ..).trans
      (add_le_add (h y hz u) hn)) (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))
  change ‖joint T s y u‖ ≤ yCost s.re y * (C*fading u)
  rw [joint,norm_div,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,sub_zero,Complex.norm_of_nonneg hz.le,yCost,Real.rpow_sub_one hz.ne',
    Real.rpow_def_of_pos hz]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) hz.le).trans
  rw [mul_comm s.re (Real.log y)]
  exact le_of_eq (by ring)

theorem joint_first {y : ℝ} (hy : 0 < y) (T : ℝ) (s : ℂ) :
    (∫ u, joint T s y u) = densityM (kernelT T) s y := by
  unfold joint bpair
  simp_rw [← reflect_piece hy]
  rw [integral_div,integral_mul_const];rfl

theorem positive_abs {T : ℝ} (ht : 1 ≤ T) {s : ℂ} (hs : 0 < s.re) (hu : s.re < 1/3) :
    IntegrableOn (densityM (kernelT T) s) (Set.Ioi 0) := by
  apply (joint_cost ht hs hu).integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact joint_first hy T s

theorem joint_second (T : ℝ) (s : ℂ) (u : ℝ) :
    (∫ y in Set.Ioi (0:ℝ), joint T s y u) =
      momentM (waveKernel 1 u) s * (MX18.density T u:ℂ) := by
  rw [momentM,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [joint,bpair,← reflect_piece hy,densityM,waveKernel,if_pos rfl]
  by_cases h : u = 0
  · simp [h,MX18.density]
  rw [agree_real y u h];ring

theorem ordinary_bk {T : ℝ} (ht : 1 ≤ T) (sp : BK313) {s : ℂ}
    (h : s.re ∈ Set.Ioo (7/32) (1/4)) : mell T s = momentM (kernelT T) s := by
  have a : 0 < s.re := by linarith [h.1]
  have b : s.re < 1/3 := by linarith [h.2]
  have hx : momentM (kernelT T) s = ∫ u, ∫ y in Set.Ioi (0:ℝ), joint T s y u := by
    rw [← integral_integral_swap (joint_cost ht a b)]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
      (joint_first hy T s).symm)
  obtain ⟨hi,eq⟩ := shiftM ht a
  rw [hx,← eq]
  have e (u : ℝ) : (∫ y in Set.Ioi (0:ℝ), joint T s y u) =
      (rawM T s u+rawM T s (-u))/2 := by
    have d := sp.maass s.re h.1 (by linarith [h.2]) 1 (.inl rfl) u (by norm_num)
    rw [joint_second,d.bk313 _ rfl,raw_pair a]
  simp_rw [e]
  rw [integral_div,integral_add hi hi.comp_neg,integral_neg_eq_self (rawM T s) volume]
  ring

end Spec

end Estimate
end MX19
