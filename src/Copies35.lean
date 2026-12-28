import Final35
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
open scoped ComplexInnerProductSpace
open Module
variable {U : CuspSpace32} {m n p q r d e k : ℕ} {h : Bool} {F G : Field31}

def Period35 (F : Field31) :=
  ∀ y : ℝ, 0 < y → Function.Periodic (fun x => F x y) 1
def Cont35 (F : Field31) :=
  ∀ y : ℝ, 0 < y → Continuous (fun x => F x y)

theorem copies35 [Fact p.Prime] {f : ℝ → ℂ} (u : Function.Periodic f 1)
    (v : Continuous f) (m : ℕ) :
    four31 (fun x => ∑ i : ZMod p, f ((i.val:ℝ)/p+x)) (p*m) = (p:ℂ)*four31 f (p*m) := by
  have hp := (Fact.out (p:=p.Prime)).pos
  let W := fun x : ℝ => tone31 (p*m) x * f x
  have c : Continuous W := by unfold W tone31;fun_prop
  have e (x : ℝ) : tone31 (p*m) x * (∑ i : ZMod p, f ((i.val:ℝ)/p+x)) =
      ∑ i : ZMod p, W ((i.val:ℝ)/p+x) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have t : tone31 (p*m) ((i.val:ℝ)/p) = 1 := by
      unfold tone31
      rw [← Complex.exp_int_mul_two_pi_mul_I (-((m:ℤ)*i.val))]
      congr 1
      push_cast
      field_simp [show (p:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne']
    unfold W
    rw [tone_add31,t,one_mul]
  have a (i : ZMod p) : (∫ x in (0:ℝ)..1, W ((i.val:ℝ)/p+x)) = four31 f (p*m) := by
    rw [intervalIntegral.integral_comp_add_left,add_zero]
    have t := (period31 u (p*m)).intervalIntegral_add_eq ((i.val:ℝ)/p) 0
    rw [zero_add] at t
    exact t
  unfold four31
  simp_rw [e]
  have H (i : ZMod p) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (fun x => W ((i.val:ℝ)/p+x)) volume 0 1 :=
    (c.comp (continuous_const.add continuous_id')).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum H]
  change ∑ i : ZMod p, (∫ x in (0:ℝ)..1, W ((i.val:ℝ)/p+x)) = _ * four31 f (p*m)
  refine (sum_congr rfl (fun i _ => a i)).trans ?_
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]

def lowerSum35 (p : ℕ) [Fact p.Prime] (F : Field31) (z : ℍ) :=
  ∑ i : ZMod p, pull33 F (lower33 p i z)

theorem lowerXY35 [Fact p.Prime] (eq : ∀ z, pull33 G z = lowerSum35 p F z)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    dilate31 p G x y = ∑ i : ZMod p, F ((i.val:ℝ)/p+x) y := by
  have hp := (Fact.out (p:=p.Prime)).pos
  let z : ℍ := ⟨⟨x,y⟩,hy⟩
  change pull33 (dilate31 p G) z = _
  rw [zoomval33 hp.ne',eq,lowerSum35]
  apply sum_congr rfl
  intro i _
  let w : ℍ := ⟨⟨(i.val:ℝ)/p+x,y⟩,hy⟩
  have t : lower33 p i (zoom33 hp.ne' z) = w := by
    apply UpperHalfPlane.ext
    change ((p:ℂ)*((⟨x,y⟩:ℂ)) + i.val)/p = (⟨(i.val:ℝ)/p+x,y⟩:ℂ)
    rw [show (⟨x,y⟩:ℂ) = (x:ℂ)+y*Complex.I by exact (Complex.re_add_im (⟨x,y⟩:ℂ)).symm,
      show (⟨(i.val:ℝ)/p+x,y⟩:ℂ) = (((i.val:ℝ)/p+x:ℝ):ℂ)+y*Complex.I by
        exact (Complex.re_add_im (⟨(i.val:ℝ)/p+x,y⟩:ℂ)).symm]
    push_cast
    field_simp [show (p:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne']
    ring
  rw [t]
  rfl

theorem lowerProj35 [Fact p.Prime] (u : Period35 F) (v : Cont35 F)
    (w : Period35 G) (a : Cont35 G) (eq : ∀ z, pull33 G z = lowerSum35 p F z)
    (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    scaled31 G m t = (Real.sqrt p:ℂ) * scaled31 F (p*m) t := by
  have hp := (Fact.out (p:=p.Prime)).pos
  have e := project31 w a hp (Nat.mul_pos hp hm) ht
  rw [if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp] at e
  have hy : 0 < t/((p*m:ℕ):ℝ) := by positivity
  rw [scaled31] at e
  simp_rw [lowerXY35 eq hy] at e
  rw [copies35 (u _ hy) (v _ hy) m] at e
  apply mul_left_cancel₀ (show (Real.sqrt p:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (by positivity))
  rw [← e,← mul_assoc (Real.sqrt p:ℂ),← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),
    Complex.ofReal_natCast,scaled31]
  ring

end Spec

end Estimate
end MX19
