import Kernel82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

variable {a₀ a₁ D Z : ℝ}
theorem rotor_int (T : MX18.Test) (X : ℕ) (a : ℝ) (x : Trip) :
    Integrable (fun y => rotor a (freq X x y) * T.f y) := by
  apply (T.int.norm.const_mul |a|).mono'
  · have hf : Continuous (fun y => rotor a (freq X x y)) := by
      unfold rotor freq
      simp only [Real.fourierChar_apply]
      fun_prop
    exact hf.aestronglyMeasurable.mul T.int.aestronglyMeasurable
  filter_upwards with y
  simp only [rotor,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,le_refl]

theorem arch_lip (T : MX18.Test) (X : ℕ) (x : Trip)
    (ha : 0≤a₀) (hc : a₀≤a₁) (ht : a₁≤D)
    (hz : ∀ y : ℝ, T.f y ≠ 0 → |freq X x y| ≤ Z) :
    ‖arch T X a₁ x - arch T X a₀ x‖ ≤
      (a₁-a₀)*(1+2*π*D*Z)*MX19.derivMass T 0 := by
  rw [arch_eq,arch_eq,←integral_sub (rotor_int ..) (rotor_int ..)]
  simp only [MX19.derivMass,Function.iterate_zero_apply]
  rw [←integral_const_mul]
  apply norm_integral_le_of_norm_le (T.int.norm.const_mul _)
  filter_upwards with y
  by_cases hy : T.f y = 0
  · simp [hy]
  rw [←sub_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (lip_rotor ha hc ht _).trans
  have hd := ha.trans (hc.trans ht)
  have hx := hz y hy
  gcongr

theorem test_support (hm : 0<M) {y : ℝ}
    (hy : (MX79.test H M hm).f y ≠ 0) : 0≤y ∧ y≤2*M := by
  have ha : win H M y ≠ 0 := fun h => hy (by simp [MX79.test,h])
  have hm' : (0:ℝ)<M := by positivity
  exact ⟨le_of_not_gt fun h => ha (outside hm (.inl h.le)),
    le_of_not_gt fun h => ha (outside hm (.inr (by linarith)))⟩

end MX82

