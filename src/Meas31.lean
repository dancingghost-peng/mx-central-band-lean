import Build31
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

open scoped Topology

theorem order_meas31 (f : ℝ → ℂ) (hf : Measurable f) :
    Measurable (fun z : ℝ × ℝ => JJ (f z.1) (Real.exp z.2)) := by
  have e (z : ℝ × ℝ) := j_form (f z.1) (Real.exp_pos z.2)
  simp_rw [e]
  unfold pl PS
  apply Measurable.mul
  · unfold ray;fun_prop
  apply Measurable.tsum;intro n
  have hc : Measurable (fun z : ℝ × ℝ => jConst (f z.1) n) :=
    (jc_diff n).continuous.measurable.comp (hf.comp measurable_fst)
  exact hc.mul (by unfold sqY;fun_prop)

theorem k_meas31 :
    Measurable (fun z : ℝ × ℝ => KK (2*Complex.I*z.1) (Real.exp z.2)) := by
  let F := fun z : (ℝ × ℝ) × ℝ =>
    (Real.exp (-(4*π*Real.exp z.1.2)*Real.cosh z.2):ℂ) * Complex.cosh (2*Complex.I*z.1.1*z.2)
  have h : Continuous F := by unfold F;fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Set.Ioi 0))).measurable

def waveM31 (sg : ℤ) (u x : ℝ) :=
  if sg = 1 then (π:ℂ)*Complex.I / Complex.sinh (π*u:ℂ) *
      (JJ (2*Complex.I*u) (Real.exp x) - JJ (-2*Complex.I*u) (Real.exp x))
  else 4 * Complex.cosh (π*u:ℂ) * KK (2*Complex.I*u) (Real.exp x)

theorem waveM31_meas (sg : ℤ) :
    Measurable (fun z : ℝ × ℝ => waveM31 sg z.1 z.2) := by
  unfold waveM31
  by_cases he : sg = 1
  · simp only [if_pos he]
    exact Measurable.mul (by fun_prop)
      ((order_meas31 (fun x => 2*Complex.I*x) (by fun_prop)).sub
        (order_meas31 (fun x => -2*Complex.I*x) (by fun_prop)))
  · simp only [if_neg he]
    exact Measurable.mul (by fun_prop) k_meas31

theorem transform31_meas {χ : ℝ → ℂ} (p : Test)
    (hc : ∀ x, χ (Real.exp x) = p.f x) (sg : ℤ) (t : ℝ) :
    Measurable (transformE χ sg t) := by
  let G := fun z : ℝ × ℝ => shiftTest χ t (Real.exp z.2) * waveM31 sg z.1 z.2
  have m : Measurable G := by
    apply Measurable.mul _ (waveM31_meas sg)
    have h := p.sm.continuous
    simp_rw [shiftTest,hc,Real.log_exp]
    apply Continuous.measurable;fun_prop
  have e : transformE χ sg t = fun u => if u = 0 then transformE χ sg t 0 else
      ∫ x, G (u,x) := by
    funext u;split
    next h => rw [h]
    next h =>
      unfold transformE transform pair G waveM31
      have hn : (u:ℂ) ≠ 0 := by exact_mod_cast h
      simp only [waveKernel,evenJ,if_neg hn,JJ,KK]
  rw [e]
  exact Measurable.ite (by simp) measurable_const
    (m.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem line_meas31 {N : ℕ} {χ : ℝ → ℂ} (p : Test)
    (hc : ∀ x, χ (Real.exp x) = p.f x) (sg : ℤ) (t : ℝ) (x y : ℕ) (m : DivAt N) :
    AEStronglyMeasurable (densityLine N χ sg t x y m) volume :=
  by
    apply Measurable.aestronglyMeasurable
    exact ((transform31_meas p hc sg t).mul (unit31_meas m x)).mul (by fun_prop)

end Spec

end Estimate
end MX19
