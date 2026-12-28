import KForm30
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
def step30 (v : ℂ) (f g : ℝ → ℂ) (y : ℝ) := v*f y - wave30 y*g y
def ladder30 {σ v : ℂ} {f g : ℝ → ℂ}
    (h₁ : ∀ y, 0 < y → HasDerivAt f (step30 v f g y/y) y)
    (h₂ : ∀ y, 0 < y → HasDerivAt g ((-(v+1)*g y + σ*wave30 y*f y)/y) y) :
    Radial σ (v^2) f where
  δ := step30 v f g
  first := h₁
  second y hy := by
    have hw : HasDerivAt wave30 (↑(4*π:ℝ)) y := by
      simpa only [mul_one] using! ((hasDerivAt_id' y).const_mul (4*π)).ofReal_comp
    have hn := Complex.ofReal_ne_zero.mpr hy.ne'
    change HasDerivAt (fun x => v*f x-wave30 x*g x) _ y
    convert! ((h₁ y hy).const_mul v).sub (hw.mul (h₂ y hy)) using 1
    unfold step30 wave30;push_cast;field_simp;ring

theorem shchain (v : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => intK v (sqY x)) (-intK (v-1) (sqY y)*↑(2*ray y*(2*π))) y := by
  have hx : 0 < sqY y := by unfold sqY;positivity
  simpa only [Function.comp_def,Complex.real_smul,mul_comm] using! (intK_der v hx).scomp y (dsqY y)

theorem k_low (v : ℂ) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (KK v) (step30 (-v) (KK v) (KK (v-1)) y / y) y := by
  have e := ((dpl hy (-v)).const_mul (1/2:ℂ)).mul (shchain v hy)
  have hx : KK v =ᶠ[𝓝 y] (fun t => (1/2)*pl (ray t) (-v)*intK v (sqY t)) :=
    by filter_upwards [Ioi_mem_nhds hy] with x h;exact kk_eq v h
  apply HasDerivAt.congr_of_eventuallyEq _ hx
  convert! e using 1
  rw [intK_eq v hy,intK_eq (v-1) hy,step30,wav_eq,pl_neg,
    show pl (ray y) (v-1) = pl (ray y) v / ray y by
      exact (eq_div_iff (Complex.ofReal_ne_zero.mpr (ray_pos hy).ne')).mpr (by rw [← pmul (ray_pos hy),sub_add_cancel])]
  have hn := Complex.ofReal_ne_zero.mpr hy.ne'
  have he := pl_ne (ray y) v
  have hr : (ray y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ray_pos hy).ne'
  push_cast
  field_simp
  unfold ray;push_cast;ring

def k_radial (v : ℂ) : Radial (-1) (v^2) (KK v) := by
  have h (y : ℝ) (hy : 0 < y) := k_low (-(v-1)) y hy
  have u : Radial (-1) ((-v)^2) (KK v) := by
    apply ladder30 (k_low v)
    intro y hy
    have q := h y hy
    rw [kk_even,show -(v-1)-1 = -v by ring,step30,kk_even v] at q
    convert! q using 1
    ring
  rw [neg_sq] at u
  exact u

end Spec

end Estimate
end MX19
