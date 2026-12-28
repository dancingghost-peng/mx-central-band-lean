import Green37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


def U37 (z : ℍ) (w : ℂ) :=
  ((w.re-z.re)^2+z.im^2)/(2*z.im*w.im) + w.im/(2*z.im) - 1
def X37 (z : ℍ) (w : ℂ) := (w.re-z.re)/(z.im*w.im)
def XX37 (z : ℍ) (w : ℂ) := 1/(z.im*w.im)
def Y37 (z : ℍ) (w : ℂ) := 1/(2*z.im)-((w.re-z.re)^2+z.im^2)/(2*z.im*w.im^2)
def YY37 (z : ℍ) (w : ℂ) := ((w.re-z.re)^2+z.im^2)/(z.im*w.im^3)

theorem U37eq (z w : ℍ) : U37 z w = u37 z w := by
  have a := z.im_ne_zero
  have b := w.im_ne_zero
  simp only [U37,u37,UpperHalfPlane.cosh_dist',UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
  field_simp
  ring

theorem U37cont (z : ℍ) (w : ℂ) (h : H37 w) : ContinuousAt (U37 z) w := by
  have b : w.im ≠ 0 := ne_of_gt h
  have a := z.im_ne_zero
  unfold U37
  fun_prop (disch:=simp [a,b])

theorem U37x (z : ℍ) : Jet37 (U37 z) (X37 z) (XX37 z) 1 where
  f0 := U37cont z
  f1 w h := by
    have b : w.im ≠ 0 := ne_of_gt h
    have a := z.im_ne_zero
    unfold X37
    fun_prop (disch:=simp [a,b])
  f2 w h := by
    have b : w.im ≠ 0 := ne_of_gt h
    have a := z.im_ne_zero
    unfold XX37
    fun_prop (disch:=simp [a,b])
  d0 w h := by
    have b : w.im ≠ 0 := ne_of_gt h
    have a := z.im_ne_zero
    simp only [HasLineDerivAt,U37,X37,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      Complex.one_re,Complex.one_im,smul_eq_mul,mul_zero,mul_one,add_zero]
    have t := ((((hasDerivAt_id' (0:ℝ)).const_add w.re).sub_const z.re).pow 2).add_const
      (z.im^2)
    convert! (((t.div_const (2*z.im*w.im)).add_const (w.im/(2*z.im))).sub_const 1) using 1
    norm_num;field_simp
  d1 w _ := by
    simp only [HasLineDerivAt,X37,XX37,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      Complex.one_re,Complex.one_im,smul_eq_mul,mul_zero,mul_one,add_zero]
    exact (((hasDerivAt_id' (0:ℝ)).const_add w.re).sub_const z.re).div_const _

theorem U37y (z : ℍ) : Jet37 (U37 z) (Y37 z) (YY37 z) Complex.I where
  f0 := U37cont z
  f1 w h := by
    have b : w.im ≠ 0 := ne_of_gt h
    have a := z.im_ne_zero
    unfold Y37
    fun_prop (disch:=simp [a,b])
  f2 w h := by
    have b : w.im ≠ 0 := ne_of_gt h
    have a := z.im_ne_zero
    unfold YY37
    fun_prop (disch:=simp [a,b])
  d0 w h := by
    have b : w.im ≠ 0 := ne_of_gt h
    have a := z.im_ne_zero
    simp only [HasLineDerivAt,U37,Y37,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      Complex.I_re,Complex.I_im,smul_eq_mul,mul_zero,mul_one,add_zero]
    have t := (hasDerivAt_id' (0:ℝ)).const_add w.im
    have u := (hasDerivAt_const (0:ℝ) ((w.re-z.re)^2+z.im^2)).div
      (t.const_mul (2*z.im)) (by simp [a,b])
    convert! ((u.add (t.div_const (2*z.im))).sub_const 1) using 1
    norm_num [Pi.pow_apply];field_simp;ring
  d1 w h := by
    have b : w.im ≠ 0 := ne_of_gt h
    have a := z.im_ne_zero
    simp only [HasLineDerivAt,Y37,YY37,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      Complex.I_re,Complex.I_im,smul_eq_mul,mul_zero,mul_one,add_zero]
    have t := (hasDerivAt_id' (0:ℝ)).const_add w.im
    have u := (hasDerivAt_const (0:ℝ) ((w.re-z.re)^2+z.im^2)).div
      ((t.pow 2).const_mul (2*z.im)) (by simp [a,b])
    convert! u.const_sub (1/(2*z.im)) using 1
    norm_num [Pi.pow_apply];field_simp

theorem gradient37 (z : ℍ) (w : ℂ) (h : H37 w) :
    w.im^2 * (X37 z w ^ 2 + Y37 z w ^ 2) = U37 z w * (U37 z w + 2) ∧
    w.im^2 * (XX37 z w + YY37 z w) = 2 * (U37 z w+1) := by
  have b : w.im ≠ 0 := ne_of_gt h
  have a := z.im_ne_zero
  unfold X37 Y37 U37 XX37 YY37
  constructor <;> field_simp <;> ring

end Spec
end Estimate
end MX19
