import Transfer37
import Moment37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


variable {s l : ℝ} {f : ℂ → ℝ}

theorem lapPoint37 (z w : ℍ) (s : ℝ) {b d : ℂ → ℝ}
    (t : ∀ x, H37 x → -(x.im^2)*(b x+d x) = l * f x) :
    w.im^2 * sum37 z s f b d w =
      6*(s*(s+2))*K37 1 (onH37 f) z s w -
      18*(s+1)*K37 2 (onH37 f) z s w +
      (12+l)*K37 3 (onH37 f) z s w := by
  have h : H37 w := w.im_pos
  obtain ⟨i,j⟩ := gradient37 z w h
  have b₀ := t w h
  rw [UpperHalfPlane.coe_im] at i j b₀
  simp only [sum37,cut37,second37,if_pos h,K37,onH37,← U37eq,cap37]
  split
  · linear_combination
      6 * (s-U37 z w) * f w * i -
      3 * (s-U37 z w)^2 * f w * j + (s-U37 z w)^3 * b₀
  ring

theorem balance37 (hf : Classical37 l f) (z : ℍ) (e : 0 < s) :
    6*(s*(s+2))*M37 1 (onH37 f) z s -
    18*(s+1)*M37 2 (onH37 f) z s +
    (12+l)*M37 3 (onH37 f) z s = 0 := by
  have c := hf.cont
  obtain ⟨a,b,u,d,x,y,r⟩ := hf
  have j := zero37 z e x y
  simp_rw [lapPoint37 z _ s r] at j
  have v := K37int c z e
  have a₁ := (v 1).const_mul (6*(s*(s+2)))
  have a₂ := (v 2).const_mul (18*(s+1))
  have a₃ := (v 3).const_mul (12+l)
  have t := (integral_add (a₁.sub a₂) a₃).symm.trans j
  simp only [Pi.sub_apply] at t
  rw [integral_sub a₁ a₂,integral_const_mul,integral_const_mul,integral_const_mul] at t
  exact t

end Spec
end Estimate
end MX19
