import Path81
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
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

theorem lip_char (a b : ℝ) : ‖(𝐞 a:ℂ) - (𝐞 b:ℂ)‖ ≤ 2*π*|a-b| := by
  have he : (𝐞 a:ℂ) - (𝐞 b:ℂ) = ((𝐞 (a-b):ℂ)-1) * (𝐞 b:ℂ) := by
    rw [sub_mul,one_mul,←Circle.coe_mul,←AddChar.map_add_eq_mul,sub_add_cancel]
  rw [he,norm_mul,Circle.norm_coe,mul_one,Real.fourierChar_apply,
    mul_comm _ Complex.I]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]

def rotor (v z : ℝ) := (v:ℂ) * (𝐞 (z*v):ℂ)

theorem lip_rotor {a c D : ℝ} (ha : 0≤a) (hc : a≤c) (ht : c≤D)
    (z : ℝ) :
    ‖rotor c z - rotor a z‖ ≤ (c-a)*(1+2*π*D*|z|) := by
  have he : rotor c z - rotor a z = ((c:ℂ)-a) * (𝐞 (z*c):ℂ) +
      (a:ℂ)*((𝐞 (z*c):ℂ)-(𝐞 (z*a):ℂ)) := by unfold rotor;ring
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Circle.norm_coe,mul_one,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hc),Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ha]
  have hh := lip_char (z*c) (z*a)
  rw [←mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hc)] at hh
  exact (add_le_add le_rfl (mul_le_mul (hc.trans ht) hh (norm_nonneg _) (ha.trans (hc.trans ht)))).trans_eq (by ring)

def freq (X : ℕ) (x : Trip) (y : ℝ) := (x.2.2:ℝ)*(X/x.1-y)
theorem arch_eq (T : MX18.Test) (X : ℕ) (a : ℝ) (x : Trip) :
    arch T X a x = ∫ y : ℝ, rotor a (freq X x y) * T.f y := by
  rw [arch,Real.fourier_real_eq,←integral_const_mul,←integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  have he : freq X x y * a = -(y*(x.2.2*a)) + (x.2.2:ℝ)*X/x.1*a := by
    unfold freq;ring
  rw [Circle.smul_def,smul_eq_mul,rotor,he,AddChar.map_add_eq_mul,Circle.coe_mul]
  ring

end MX82

