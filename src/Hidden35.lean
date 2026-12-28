import Detect35
import Circle35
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

namespace Spectrum34
variable (S : Spectrum34 U) {i : ℕ}

structure CuspModes35 (n : ℕ) (h : Bool) (i : ℕ) : Prop where
  mean : ∀ x : Line34 S n h, x.i = i → ∀ y : ℝ, 0 < y →
    four31 (fun u => x.F u y) 0 = 0
  hol : h = true → ∀ x : Line34 S n h, x.i = i → ∀ y : ℝ, 0 < y →
    ∀ m : ℕ, 0 < m → four31 (fun u => x.F (-u) y) m = 0

theorem detect (C : Charts34 S) (sf : Squarefree n) (b : S.CuspModes35 n h i) :
    S.Detect35 n h i := by
  intro x hi
  by_contra! hn
  have vanish (y : ℝ) (hy : 0 < y) (m : ℕ) : four31 (fun u => x.F u y) m = 0 := by
    by_cases v : m = 0
    · subst m
      exact b.mean x hi _ hy
    have hm := Nat.pos_of_ne_zero v
    have u := hn m hm (y*m) (by positivity)
    rw [scaled31,mul_div_cancel_right₀ _ (by positivity : (m:ℝ) ≠ 0)] at u
    exact (mul_eq_zero.mp u).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))
  have rev (y : ℝ) (hy : 0 < y) (m : ℕ) (hm : 0 < m) :
      four31 (fun u => x.F (-u) y) m = 0 := by
    by_cases mh : h = true
    · exact b.hol mh x hi y hy m hm
    let c : ℂ := if (C sf x).odd then -1 else 1
    have e (u : ℝ) : x.F (-u) y = c * x.F u y :=
      (C sf x).sign (Bool.eq_false_iff.mpr mh) u y hy
    have t := vanish y hy m
    unfold four31 at t ⊢
    simp_rw [e,mul_left_comm (tone31 m _) c]
    rw [intervalIntegral.integral_const_mul,t,mul_zero]
  have z (w : ℍ) : pull33 x.F w = 0 :=
    circleZero35 ((C sf x).periodic w.im w.im_pos) ((C sf x).cont w.im w.im_pos)
      (vanish w.im w.im_pos) (rev w.im w.im_pos) w.re
  have u : pet32 (μ33 n) x.F x.F = 0 := by
    rw [μ33,Ω33,pet33]
    simp [dot33,z]
  rw [Line34.F,(S.block n h x.i).iso,inner_self_eq_norm_sq_to_K] at u
  have v : ‖x.v.val‖ = 1 := x.norm
  simp [v] at u

theorem chartsSimple35 (C : Charts34 S) (sf : Squarefree n) (b : S.CuspModes35 n h i)
    (l : Op34 n → ℝ) (x y : (S.block n h i).K)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (ex : S.eig35 i l x) (ey : S.eig35 i l y) :
    ∃ c : ℂ, x = c • y :=
  S.simple35 C sf (S.detect C sf b) l x y nx ny ex ey
end Spectrum34

end Spec

end Estimate
end MX19
