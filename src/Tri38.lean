import Column38
import Affine38
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup
open scoped Classical
variable {n d k : ℕ} {h : Bool} {f g : ℍ → ℂ}

namespace Tri38
variable {b : G33} (u : Tri38 d b) (hd : d ≠ 0)
def slope : ℝ := (u.m:ℝ)*u.m/d
def shift : ℝ := (u.m:ℝ)*u.r/d

theorem positive (hd : d ≠ 0) : 0 < u.slope := by
  have := u.pos
  unfold slope
  positivity

def arg (hd : d ≠ 0) := affine38 (u.positive hd) u.shift

theorem val (hd : d ≠ 0) (z : ℍ) :
    (u.arg hd z : ℂ) = (u.m:ℂ)*u.m/d*z + (u.m:ℂ)*u.r/d := by
  change (u.slope:ℂ)*z+(u.shift:ℂ) = _
  simp only [slope,shift,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_intCast]

theorem bottom (hd : d ≠ 0) (z : ℍ) :
    (d:ℂ)*hd33 u.A (u.arg hd z) = (u.m:ℂ)*hd33 b z := by
  have e : (u.m:ℂ)*b 1 1 = (u.m:ℂ)*u.r*u.A 1 0 + d*u.A 1 1 := by exact_mod_cast u.e
  have c : (b 1 0:ℂ) = (u.m:ℂ)*u.A 1 0 := by exact_mod_cast u.c
  have nz : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  rw [hd33,hd33,u.val hd,c]
  field_simp
  linear_combination -e

theorem top (hd : d ≠ 0) (z : ℍ) :
    (d:ℂ)*((u.A 0 0:ℂ)*(u.arg hd z:ℂ)+u.A 0 1) =
    (u.m:ℂ)*d*((b 0 0:ℂ)*z+b 0 1) := by
  have e : (u.m:ℂ)*d*b 0 1 = (u.m:ℂ)*u.r*u.A 0 0 + d*u.A 0 1 := by exact_mod_cast u.b
  have a : (d:ℂ)*b 0 0 = (u.m:ℂ)*u.A 0 0 := by exact_mod_cast u.a
  have nz : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  rw [u.val hd]
  field_simp
  linear_combination -e - (u.m:ℂ)*z*a

theorem moved (hd : d ≠ 0) (z : ℍ) :
    u.A • u.arg hd z = zoom33 hd (b • z) := by
  apply UpperHalfPlane.ext
  change _ = (d:ℂ)*((b • z : ℍ):ℂ)
  rw [sl33,sl33,← mul_div_assoc,div_eq_div_iff (nzden33 _ _) (nzden33 _ _)]
  apply mul_left_cancel₀ (show (d:ℂ) ≠ 0 by exact_mod_cast hd)
  linear_combination hd33 b z * u.top hd z -
    ((d:ℂ)*((b 0 0:ℂ)*z+b 0 1)) * u.bottom hd z

theorem phase (hd : d ≠ 0) (h : Bool) (k : ℕ) (z : ℍ) :
    phase33 h k (hd33 u.A (u.arg hd z)) = phase33 h k (hd33 b z) := by
  rw [← phase_mul33 hd h k (hd33 u.A _),u.bottom hd,phase_mul33 u.pos.ne']

theorem slash (hd : d ≠ 0) (h : Bool) (k : ℕ) (f : ℍ → ℂ) :
    Slash33 h k b (f ∘ zoom33 hd) = (Slash33 h k u.A f) ∘ u.arg hd := by
  funext z
  simp only [Function.comp_apply,Slash33,u.phase hd,u.moved hd]
end Tri38

end Spec
end Estimate
end MX19
