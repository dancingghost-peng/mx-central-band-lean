import Real33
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
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup

def Slash33 (h : Bool) (k : ℕ) (g : G33) (f : ℍ → ℂ) (z : ℍ) :=
  star (phase33 h k (hd33 g z)) * f (g • z)
def Autom33 (n : ℕ) (h : Bool) (k : ℕ) (f : ℍ → ℂ) :=
  ∀ g ∈ Gamma0 n, ∀ z, f (g • z) = phase33 h k (hd33 g z) * f z

theorem mult33 {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (h : Bool) (k : ℕ) :
    phase33 h k (x*y) = phase33 h k x * phase33 h k y := by
  rw [phase33,phase33,phase33,if_neg (mul_ne_zero hx hy),if_neg hx,if_neg hy,star_mul,
    mul_comm (star y),mul_div_mul_comm,mul_pow]

theorem nzden33 (g : G33) (z : ℍ) : hd33 g z ≠ 0 := by
  intro u
  have m := (g • z).ne_zero
  rw [sl33,u,div_zero] at m
  exact m rfl

theorem cocycle33 (g b : G33) (z : ℍ) :
    hd33 (g*b) z = hd33 g (b • z) * hd33 b z := by
  have t : ((b • z : ℍ):ℂ)*hd33 b z = (b 0 0:ℂ)*z + b 0 1 := by
    rw [sl33,div_mul_cancel₀ _ (nzden33 _ _)]
  have d (i : Fin 2) : (g*b : G33) 1 i = g 1 0*b 0 i + g 1 1*b 1 i := by
    change (g.val*b.val) 1 i = _
    rw [Matrix.mul_apply,Fin.sum_univ_two]
  rw [hd33,hd33,d,d,add_mul,mul_assoc,t,hd33]
  push_cast
  ring

theorem slashprod33 (h : Bool) (k : ℕ) (g b : G33) (f : ℍ → ℂ) (z : ℍ) :
    Slash33 h k (g*b) f z = Slash33 h k b (Slash33 h k g f) z := by
  rw [Slash33,Slash33,Slash33,cocycle33,mult33 (nzden33 _ _) (nzden33 _ _),star_mul,
    mul_smul,mul_assoc]
theorem autoi33 {n k : ℕ} {h : Bool} {f : ℍ → ℂ} :
    Autom33 n h k f ↔ ∀ g ∈ Gamma0 n, Slash33 h k g f = f := by
  constructor
  · intro a g hg
    funext z
    rw [Slash33,a g hg,← mul_assoc,mul_comm (star _),unitphase33,one_mul]
  intro a g hg z
  have t := congrFun (a g hg) z
  unfold Slash33 at t
  exact (show f (g • z) = phase33 h k (hd33 g z) *
    (star (phase33 h k (hd33 g z)) * f (g • z)) by rw [← mul_assoc,unitphase33,one_mul]).trans
    (congrArg (_ * ·) t)

end Spec

end Estimate
end MX19
