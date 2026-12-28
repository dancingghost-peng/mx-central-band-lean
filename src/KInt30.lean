import Base30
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

def sch (ν : ℂ) (r x : ℝ) := lk ν 1 x * lx r x⁻¹
def intK (ν : ℂ) (r : ℝ) := ∫ x in Set.Ioi (0:ℝ), sch ν r x
theorem sch_meas (ν : ℂ) (r : ℝ) : Measurable (sch ν r) := by unfold sch lk lx pl;fun_prop
theorem nlx (r x : ℝ) : ‖lx r x‖ = Real.exp (-(r*x)) := by simp [lx,Complex.norm_exp]
theorem sch_rec {x : ℝ} (hx : 0 < x) (v : ℂ) (r : ℝ) :
    sch (v+1) r x = sch v r x * (x:ℂ) := by
  rw [sch,sch,lk,lk,show v+1-1 = v-1+1 by ring,pmul hx]
  ring

theorem sch_int_aux (n : ℕ) (v : ℂ) (h : 0 < v.re+n) (r : ℝ) (hr : 0 < r) :
    IntegrableOn (sch v r) (Set.Ioi 0) := by
  induction n generalizing v r with
  | zero =>
    apply (lk_integral (a:=v) (by simpa using h) zero_lt_one).norm.mono'
      (sch_meas v r).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h0 : 0 < x := hx
    rw [sch,norm_mul,nlx]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by simp;positivity))
  | succ n ih =>
    push_cast at h
    have u := ih (v+1) (by simp;linarith) (r/2) (by positivity)
    apply (u.norm.div_const (r/2)).mono' (sch_meas v r).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h0 : 0 < x := hx
    rw [sch_rec h0,norm_mul,Complex.norm_of_nonneg h0.le,sch,sch,norm_mul,norm_mul,nlx,nlx,
      le_div_iff₀ (by positivity)]
    have e : Real.exp (-(r*x⁻¹))*(r/2) ≤ Real.exp (-(r/2*x⁻¹))*x := by
      rw [← div_le_iff₀ h0,div_eq_mul_inv,mul_assoc,show -(r*x⁻¹) = -(r/2*x⁻¹)-(r/2*x⁻¹) by ring,
        Real.exp_sub,div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (r/2*x⁻¹)]) (Real.exp_pos _).le
    rw [mul_assoc,mul_assoc ‖lk v 1 x‖]
    exact mul_le_mul_of_nonneg_left e (norm_nonneg _)

theorem sch_int (v : ℂ) {r : ℝ} (hr : 0 < r) : IntegrableOn (sch v r) (Set.Ioi 0) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-v.re)
  exact sch_int_aux n v (by linarith) r hr

end Spec

end Estimate
end MX19
