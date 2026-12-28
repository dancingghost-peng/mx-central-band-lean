import Coeff41
import Circle35
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}
open scoped NNReal
variable {T a b r s : ℝ} {z w : ℂ}
namespace Piece34.Extra35
variable {P : Piece34 U39 n h} {sf : Squarefree n} (D : P.Extra35 (cusp33 regular38) sf)

theorem first_ne41 (W : D.Fourier) (j : P.Num) :
    W.first (D.pick.B j) ≠ 0 := by
  intro H
  let F := P.φ (D.pick.B j)
  have c := base38 (P.mem (D.pick.B j)).1
  have per : Period35 F := W.periodic _
  have cont : Cont35 F := W.cont _
  have vanish (y : ℝ) (hy : 0 < y) (m : ℕ) : four31 (fun u => F u y) m = 0 := by
    by_cases v : m = 0
    · subst m
      have w := noMode38 (cont y hy) (per y hy) (c.osc hy) 0
      simpa [four31,tone31] using w
    have hm := Nat.pos_of_ne_zero v
    have hn := D.rawRec41 W j (y*m) (by positivity)
    have h0 : scaled31 F 1 (y*m) = 0 := (W.shape _ _ (by positivity)).trans (by rw [H,zero_mul])
    have u := zeroRec41 hn h0 m hm
    rw [scaled31,mul_div_cancel_right₀ _ (by positivity : (m:ℝ) ≠ 0)] at u
    exact (mul_eq_zero.mp u).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))
  have rev (y : ℝ) (hy : 0 < y) (m : ℕ) (_hm : 0 < m) :
      four31 (fun u => F (-u) y) m = 0 := by
    by_cases mh : h = true
    · subst h
      exact negHol41 m c per hy
    let d : ℂ := if D.odd j then -1 else 1
    have e (u : ℝ) : F (-u) y = d * F u y :=
      D.sign j (Bool.eq_false_iff.mpr mh) u y hy
    have t := vanish y hy m
    unfold four31 at t ⊢
    simp_rw [e,mul_left_comm (tone31 m _) d]
    rw [intervalIntegral.integral_const_mul,t,mul_zero]
  have z (w : ℍ) : pull33 F w = 0 :=
    circleZero35 (per w.im w.im_pos) (cont w.im w.im_pos)
      (vanish w.im w.im_pos) (rev w.im w.im_pos) w.re
  have u : pet32 (μ33 n) F F = 0 := by
    rw [μ33,Ω33,pet33]
    simp [dot33,z]
  unfold F at u
  rw [P.iso,inner_self_eq_norm_sq_to_K] at u
  have v : ‖(D.pick.B j).val‖ = 1 := D.pick.B.orthonormal.norm_eq_one j
  simp [v] at u
end Piece34.Extra35
end Spec
end Estimate
end MX19
