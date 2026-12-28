import Expansion24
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

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X P s r m : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z : ℝ}
variable {F : Sheet} {a : ℕ → ℂ} {φ : Test}
namespace Expansion
variable (d : Expansion X P s r sgn D S F a φ m Y Z μ)
theorem k_nn : 0 ≤ d.K := mul_nonneg d.c_nn (eight_nn ..)
theorem payW (w : Plane) :
    Integrable (fun t : ℝ => ‖𝓕 (modulate φ (w 0)).f t‖ * (∫ o, d.fee w t o ∂μ)) ∧
    0 ≤ (∫ t : ℝ, ‖𝓕 (modulate φ (w 0)).f t‖ * (∫ o, d.fee w t o ∂μ)) ∧
    (∫ t : ℝ, ‖𝓕 (modulate φ (w 0)).f t‖ * (∫ o, d.fee w t o ∂μ))
       ≤ d.K * (∫ t, poly23 φ m w t) := by
  let g := fun t : ℝ => ‖𝓕 (modulate φ (w 0)).f t‖ * (∫ o, d.fee w t o ∂μ)
  have hn (t : ℝ) : 0 ≤ g t := mul_nonneg (norm_nonneg _) (d.payT w t).2.1
  have hi := (poly_int φ m w).1.const_mul d.K
  have he (t : ℝ) : g t ≤ d.K * poly23 φ m w t := by
    rw [poly23,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (d.payT w t).2.2 (norm_nonneg _)
  have hg : Integrable g := by
    apply hi.mono'
    · have hc : Continuous (𝓕 (modulate φ (w 0)).f) := (𝓕 (modulate φ (w 0)).sch).continuous
      exact hc.norm.aestronglyMeasurable.mul (d.ht w)
    filter_upwards with t
    rw [Real.norm_of_nonneg (hn t)]
    exact he t
  refine ⟨hg,integral_nonneg hn,?_⟩
  rw [← integral_const_mul]
  exact integral_mono hg hi he

def toTransform : Transform23 (s*P) X sgn D S F a φ m μ where
  cutoff := d.cutoff
  loc := d.loc
  A := d.A
  fee := d.fee
  entry := d.entry
  int := d.int
  br w t o := (d.priced w t o).1
  hf w t := (d.payT w t).1
  outer w := (d.payW w).1

def mass (φ : Test) (m : ℕ) := (∫ w : Plane, snow w)*(4^m*lineMass φ m)
theorem mass_nn (φ : Test) (m : ℕ) : 0 ≤ mass φ m := by
  have hh : 0 ≤ lineMass φ m := integral_nonneg fun t => by positivity
  exact mul_nonneg (integral_nonneg (fun w => by unfold snow; positivity)) (by positivity)
theorem joint : Integrable d.toTransform.weighted ∧
    0 ≤ (∫ w, d.toTransform.weighted w) ∧
    (∫ w, d.toTransform.weighted w) ≤ d.coeff * (2*target D X P r Y Z) * mass φ m := by
  have hi := (joint_price φ zero_le_one m).1.const_mul d.K
  have hb (w : Plane) : 0 ≤ d.toTransform.bill w := (d.payW w).2.1
  have hn (w : Plane) : 0 ≤ d.toTransform.weighted w :=
    mul_nonneg (by unfold snow; positivity) (div_nonneg (hb w) (by positivity))
  have he (w : Plane) : d.toTransform.weighted w ≤ d.K * spent23 φ 1 m w := by
    rw [spent23,mul_left_comm]
    have h : d.toTransform.weighted w = allowance 1 m w * d.toTransform.bill w := by
      rw [Transform23.weighted,allowance,snow,pow_add]
      field_simp
    rw [h]
    exact mul_le_mul_of_nonneg_left (d.payW w).2.2 (by unfold allowance; positivity)
  have hj : Integrable d.toTransform.weighted := by
    apply hi.mono'
    · have hc : Continuous snow := by
        unfold snow
        apply Continuous.inv₀
        · fun_prop
        · intro w; positivity
      have hw : AEStronglyMeasurable d.toTransform.bill volume := d.hw
      have hr : Continuous (fun w : Plane => ((1+‖w‖)^m)⁻¹) :=
        by
          apply Continuous.inv₀
          · fun_prop
          · intro w; positivity
      unfold Transform23.weighted
      simp only [div_eq_mul_inv]
      exact hc.aestronglyMeasurable.mul (hw.mul hr.aestronglyMeasurable)
    filter_upwards with w
    rw [Real.norm_of_nonneg (hn w)]
    exact he w
  refine ⟨hj,integral_nonneg hn,(integral_mono hj hi he).trans ?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (joint_price φ zero_le_one m).2 d.k_nn).trans
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (compare8 D X P r d.domain.hy d.domain.hz) d.c_nn) (mass_nn φ m)
end Expansion
end Estimate
end MX19
