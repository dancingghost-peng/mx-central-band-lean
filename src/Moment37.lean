import Cap37
import Mass37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


variable {s : ℝ} {f : ℍ → ℝ}
def K37 (k : ℕ) (f : ℍ → ℝ) (z : ℍ) (s : ℝ) (w : ℍ) := cap37 k (s-u37 z w) * f w
def M37 (k : ℕ) (f : ℍ → ℝ) (z : ℍ) (s : ℝ) := ∫ w, K37 k f z s w
theorem K37ind (k : ℕ) (f : ℍ → ℝ) (z : ℍ) (s : ℝ) :
    K37 k f z s = (ball37 z s).indicator (fun w => (s-u37 z w)^k * f w) := by
  funext w
  by_cases i : w ∈ ball37 z s
  · rw [indicator_of_mem i,K37,cap37,if_pos (sub_pos.mpr i)]
  rw [indicator_of_notMem i,K37,cap37,if_neg (fun a => i (sub_pos.mp a)),zero_mul]
theorem K37int (h : Continuous f) (z : ℍ) (e : 0 < s) (k : ℕ) :
    Integrable (K37 k f z s) := by
  rw [K37ind,integrable_indicator_iff (ball37meas z s)]
  exact ball37int (((continuous_const.sub (u37cont z)).pow k).mul h) z e

theorem M37zero (f : ℍ → ℝ) (z : ℍ) : M37 0 f z = B37 f z := by
  funext s
  rw [M37,K37ind,integral_indicator (ball37meas _ _)]
  simp only [pow_zero,one_mul,B37]

theorem M37der (h : Continuous f) (z : ℍ) (e : 0 < s) (k : ℕ) :
    HasDerivAt (M37 (k+1) f z) (((k:ℝ)+1) * M37 k f z s) s := by
  let t := s+1
  have st : s < t := by unfold t;linarith
  have tp := e.trans st
  let C := ((k:ℝ)+1) * t^k
  let b := (ball37 z t).indicator (fun w => C * |f w|)
  have ib : Integrable b :=
    (integrable_indicator_iff (ball37meas _ _)).mpr (ball37int (continuous_const.mul h.abs) z tp)
  have l (w : ℍ) : LipschitzOnWith (Real.nnabs (b w)) (fun x => K37 (k+1) f z x w) (Iio t) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    change x < t at hx
    change y < t at hy
    rw [Real.dist_eq,Real.dist_eq,Real.coe_nnabs]
    by_cases u : w ∈ ball37 z t
    · rw [show b w = C * |f w| from indicator_of_mem u _,K37,K37,← sub_mul,abs_mul,
        abs_of_nonneg (show 0 ≤ C * |f w| by unfold C;positivity)]
      apply (mul_le_mul_of_nonneg_right (capLip37 k (u37pos z w) hx hy tp) (abs_nonneg _)).trans
      unfold C
      exact le_of_eq (by ring)
    change ¬ u37 z w < t at u
    have d : ¬ 0 < x-u37 z w := by linarith
    have d' : ¬ 0 < y-u37 z w := by linarith
    simp only [K37,cap37,if_neg d,if_neg d',zero_mul,sub_self,abs_zero]
    positivity
  have a : ∀ᵐ w : ℍ, HasDerivAt (fun x => K37 (k+1) f z x w)
      (((k:ℝ)+1)*K37 k f z s w) s := by
    filter_upwards [level37 z e] with w hw
    have u := capDer37 k (s-u37 z w) (Or.inl (sub_ne_zero.mpr hw.symm))
    have v := (u.comp s ((hasDerivAt_id' s).sub_const (u37 z w))).mul_const (f w)
    simpa only [K37,Function.comp_def,mul_one,mul_assoc] using v
  rw [M37,← integral_const_mul]
  exact (hasDerivAt_integral_of_dominated_loc_of_lip (F:=K37 (k+1) f z)
    (Iio_mem_nhds st)
    (by filter_upwards [Ioi_mem_nhds e] with y hy;exact (K37int h z hy _).aestronglyMeasurable)
    (K37int h z e _) ((K37int h z e k).const_mul _).aestronglyMeasurable
    (Eventually.of_forall l) ib a).2

end Spec
end Estimate
end MX19
