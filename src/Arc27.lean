import Trig27
import Cos27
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

theorem half_power {x : ℝ} (h : 0 < x) (z : ℂ) :
    (x:ℂ)*((↑(x^2):ℂ)^(z-1/2)) = (x:ℂ)^(2*z) := by
  have e := Complex.cpow_mul_ofReal_nonneg h.le 2 (z-1/2)
  rw [Real.rpow_two,Complex.ofReal_ofNat] at e
  rw [← e]
  calc
    _ = (x:ℂ)^((1:ℂ)+2*(z-1/2)) := by
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr h.ne'),Complex.cpow_one]
    _ = _ := by ring_nf

theorem angular_half (t : ℂ) (n : ℕ) :
    Complex.betaIntegral ((n:ℂ)+1/2) (1/2+t) =
      2 * ∫ x in halfArc, angTerm t n x := by
  rw [Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc,jacobi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet halfArc from measurableSet_Ioo)] with x hx
  have hp := Real.pi_pos
  obtain ⟨l,r⟩ := hx
  have c := Real.cos_pos_of_mem_Ioo (x:=x) ⟨by linarith,r⟩
  have s := Real.sin_pos_of_pos_of_lt_pi l (by linarith)
  have h := half_power c n
  rw [show (2:ℂ)*n = ↑(2*n:ℕ) by push_cast;rfl,Complex.cpow_natCast] at h
  rw [show 1-(cosSq x:ℂ) = ↑(Real.sin x ^ 2) by
      unfold cosSq;rw [← Complex.ofReal_one,← Complex.ofReal_sub,
        sub_eq_of_eq_add (Real.sin_sq_add_cos_sq x).symm],
      show (n:ℂ)+1/2-1=n-1/2 by ring,
      show (1:ℂ)/2+t-1 = t-1/2 by ring,
      angTerm,angZ,← h,← half_power s (t),cosSq,Complex.ofReal_mul,
      Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem angular_beta (t : ℂ) (ht : 0 ≤ t.re) (n : ℕ) :
    (∫ x in Set.Ioo 0 π, angTerm t n x) =
      Complex.betaIntegral ((n:ℂ)+1/2) (1/2+t) := by
  have hp := Real.pi_pos
  have he : (fun x => angTerm t n (π-x)) = angTerm t n := by
    funext x
    simp only [angTerm,angZ,Real.cos_pi_sub,Real.sin_pi_sub,Complex.ofReal_neg,
      pow_mul,neg_sq]
  have hs := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π/2) (angTerm t n) π
  rw [he,sub_zero,show π-π/2=π/2 by ring] at hs
  have g := (angular_int t ht n).1
  have l : IntervalIntegrable (angTerm t n) volume 0 (π/2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mpr
      (g.mono_set (Set.Ioo_subset_Ioo le_rfl (by linarith)))
  have r : IntervalIntegrable (angTerm t n) volume (π/2) π :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr
      (g.mono_set (Set.Ioo_subset_Ioo (by positivity) le_rfl))
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le hp.le,
    ← intervalIntegral.integral_add_adjacent_intervals l r,← hs,angular_half,two_mul,
    intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ π/2),← setIntegral_congr_set Ioo_ae_eq_Ioc]
  rfl
end Spec

end Estimate
end MX19
