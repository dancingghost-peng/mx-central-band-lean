import Modulation25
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


theorem shift_scale (p : Test) (Y t b : ℝ) :
    (pshift p Y t).scale b = pshift (p.scale b) Y t := by
  have hz (p q : Test) (e : p.f = q.f) : p = q := by cases p; cases q; congr
  apply hz
  funext x
  simp only [Test.scale,pshift]
  ring

theorem shift_dual (p : Test) (Y t : ℝ) :
    (pshift p Y t).dual = pshift p.dual Y (-t) := by
  have hz (p q : Test) (e : p.f = q.f) : p = q := by cases p; cases q; congr
  apply hz
  funext x
  simp only [Test.dual,pshift,star_mul,neg_mul,neg_neg,opposite,star_star]
  exact mul_comm ..

theorem shift_mass (p : Test) (Y t : ℝ) : (pshift p Y t).mass = p.mass := by
  simp only [Test.mass,pshift,norm_mul,Circle.norm_coe,one_mul]

theorem shift_uniform (p : Test) : ∃ C : ℝ, 1 ≤ C ∧ ∀ Y t V : ℝ, 1+|t| ≤ V →
    testCost (pshift p Y t) (pshift p Y t).dual 1 ≤ C*V^16 := by
  obtain ⟨A,_,h⟩ := shift_bound 8 (p.scale (7/2))
  obtain ⟨B,_,g⟩ := shift_bound 8 (p.dual.scale (7/2))
  let a := (p.scale (7/2)).mass
  let b := (p.dual.scale (7/2)).mass
  let c := (p.scale (-(1/2))).mass+(p.dual.scale (-(1/2))).mass
  let C := max 1 (max c (max (a+b) (max (A+b) (B+a))))
  have hc : 1 ≤ C := le_max_left ..
  refine ⟨C,hc,?_⟩
  intro Y t V hv
  have hV : 1 ≤ V := by linarith [abs_nonneg t]
  have hm : 1 ≤ V^16 := one_le_pow₀ hV
  have ha : 0 ≤ a := integral_nonneg fun _ => by positivity
  have hb : 0 ≤ b := integral_nonneg fun _ => by positivity
  have hs : C ≤ C*V^16 := le_mul_of_one_le_right (by linarith) hm
  have hw : max c (max (a+b) (max (A+b) (B+a))) ≤ C := le_max_right ..
  simp only [max_le_iff] at hw
  simp only [testCost,shift_dual,shift_scale,shift_mass,one_mul,max_le_iff]
  refine ⟨by positivity,hw.1.trans hs,hw.2.1.trans hs,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right hw.2.2.1 (by positivity : 0 ≤ V^16))
    rw [add_mul]
    exact add_le_add (h Y t V hv) (le_mul_of_one_le_right hb hm)
  · apply le_trans _ (mul_le_mul_of_nonneg_right hw.2.2.2 (by positivity : 0 ≤ V^16))
    rw [add_mul]
    exact add_le_add (g Y (-t) V (by rwa [abs_neg])) (le_mul_of_one_le_right ha hm)

end Estimate
end MX19
