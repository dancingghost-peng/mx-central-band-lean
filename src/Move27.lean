import Small27
import Poisson27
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

def moved (T y u : ℝ) :=
  Complex.I / (π:ℂ) * besselJ (2*Complex.I*shifted4 u) (4*π*y) *
    (Real.cosh (π*u):ℂ)⁻¹ * (hk T (shifted4 u)*shifted4 u)

/-- BK (3.15) after evenness and moving the plain J Mellin contour to Im t = -4.
The zeros of hk remove the crossed poles, cosh has period 2πi. -/
def BesselMove (T : ℝ) := ∀ y : ℝ, 0 < y → kernelT T y = ∫ u : ℝ, moved T y u

theorem angle8 (u : ℝ) {a : ℝ} (ha : a ∈ Set.Ioo 0 π) :
    angZ (8+orderP u) a = (Real.sin a:ℂ)^16 * angleP u a := by
  have h := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  rw [angZ,angleP,show (2:ℂ)*(8+orderP u)=↑(16:ℕ)+2*orderP u by push_cast;ring,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr h.ne'),Complex.cpow_natCast]

theorem power8 (x u : ℝ) :
    (((4*π*Real.exp (x/2):ℝ):ℂ)/2) ^ ((8:ℂ)+orderP u) =
      (Real.exp (4*x):ℂ)*(↑(2*π:ℝ):ℂ)^8*(↑(2*π*Real.exp (x/2):ℝ):ℂ)^orderP u := by
  have h : (((4*π*Real.exp (x/2):ℝ):ℂ)/2) = (↑(2*π*Real.exp (x/2):ℝ):ℂ) := by
    push_cast;ring
  have he : Real.exp (x/2)^8 = Real.exp (4*x) := by rw [← Real.exp_nat_mul];norm_num;ring_nf
  rw [h,Complex.cpow_add _ _ (by exact_mod_cast (by positivity : 2*π*Real.exp (x/2) ≠ 0)),
    show (8:ℂ) = ↑(8:ℕ) by norm_num,Complex.cpow_natCast,← Complex.ofReal_pow,
    mul_pow,he,Complex.ofReal_mul,mul_comm (_:ℂ) (↑(Real.exp (4*x)):ℂ),Complex.ofReal_pow]

theorem moved_eq (T x u : ℝ) :
    moved T (Real.exp (x/2)) u = (Real.exp (4*x):ℂ) * (negQ T u * negA x u) := by
  have ho : 2*Complex.I*shifted4 u = 8+orderP u := by
    unfold shifted4 orderP;linear_combination (-8:ℂ)*Complex.I_sq
  have h : 0 ≤ (8+orderP u).re := by norm_num [orderP]
  have hi : (∫ a in Set.Ioo (0:ℝ) π, (Real.cos (4*π*Real.exp (x/2)*Real.cos a):ℂ)*angZ (8+orderP u) a) =
      ∫ a in Set.Ioo (0:ℝ) π, (Real.cos (4*π*Real.exp (x/2)*Real.cos a):ℂ)*(Real.sin a:ℂ)^16*angleP u a := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    rw [angle8 u ha,← mul_assoc _ (_^16:ℂ) (angleP u a)]
  rw [moved,ho,poisson_general _ _ h,hi,prefZ,power8,
    show (1:ℂ)/2+(8+orderP u)=17/2+orderP u by ring,negQ,negA]
  have he : (Real.sqrt π:ℂ)/π = (↑(Real.sqrt π):ℂ)⁻¹ := by
    have hs : (Real.sqrt π:ℂ)^2 = π := by rw [← Complex.ofReal_pow,Real.sq_sqrt Real.pi_pos.le]
    have hp := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hq := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos Real.pi_pos).ne'
    field_simp;exact hs
  simp only [div_eq_mul_inv] at he ⊢
  rw [← he]
  ring

theorem move_small {T : ℝ} (hm : BesselMove T) : Shift4 T := by
  intro x
  rw [logKernel,hm _ (Real.exp_pos _),← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (moved_eq T x))

end Spec

end Estimate
end MX19
