import Rec35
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

theorem scaledDiff35 (f g : Field31) (c : ℂ) (t : ℝ) (ht : 0 < t)
    (u : ∀ y : ℝ, 0 < y → Continuous (fun x => f x y))
    (v : ∀ y : ℝ, 0 < y → Continuous (fun x => g x y)) :
    scaled31 (f - c • g) 1 t = scaled31 f 1 t - c * scaled31 g 1 t := by
  rw [← scaledSmul35]
  unfold scaled31 four31
  simp only [Nat.cast_one,div_one,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub]
  have a : Continuous (tone31 1) := by unfold tone31;fun_prop
  rw [intervalIntegral.integral_sub (f:=fun x => tone31 1 x * f x t)
    (g:=fun x => tone31 1 x * (c * g x t))
    ((a.mul (u _ ht)).intervalIntegrable _ _)
    ((a.mul ((v _ ht).const_mul c)).intervalIntegrable _ _),mul_sub]

namespace Spectrum34
variable (S : Spectrum34 U) {i : ℕ}

def Detect35 (n : ℕ) (h : Bool) (i : ℕ) :=
  ∀ x : Line34 S n h, x.i = i →
    ∃ m, 0 < m ∧ ∃ t, 0 < t ∧ scaled31 x.F m t ≠ 0

def eig35 (i : ℕ) (l : Op34 n → ℝ) (x : (S.block n h i).K) :=
  ∀ j, (S.block n h i).T j x.val = (l j:ℂ) • x.val

variable (C : Charts34 S) (sf : Squarefree n) (detect : S.Detect35 n h i)
include detect C sf in
theorem nonzero35 (x : Line34 S n h) (hi : x.i = i) : (C sf x).first ≠ 0 := by
  obtain ⟨m,hm,t,ht,u⟩ := detect x hi
  intro e
  rw [(C sf x).coeff m hm t ht,e,zero_mul,zero_mul] at u
  exact u rfl

include detect C sf in
theorem kernel35 (l : Op34 n → ℝ) (x : (S.block n h i).K)
    (e : S.eig35 i l x) (v : ∀ t, 0 < t → scaled31 ((S.block n h i).φ x.val) 1 t = 0) :
    x = 0 := by
  by_contra ne
  let c : ℂ := (‖x‖:ℂ)⁻¹
  have unit : ‖c • x‖ = 1 := by
    rw [norm_smul,show ‖c‖ = ‖x‖⁻¹ by simp [c],inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  have ev : S.eig35 i l (c • x) := by
    intro j
    rw [Submodule.coe_smul,map_smul,e j,smul_comm]
  let y : Line34 S n h := ⟨i,c • x,unit,l,ev⟩
  obtain ⟨m,hm,t,ht,u⟩ := detect y rfl
  have b : scaled31 y.F 1 t = 0 := by
    change scaled31 ((S.block n h i).φ (c • x).val) 1 t = 0
    rw [Submodule.coe_smul,map_smul,scaledSmul35,v t ht,mul_zero]
  rw [(C sf y).coeff 1 one_pos t ht,(C sf y).one,Complex.ofReal_one,mul_one] at b
  rw [(C sf y).coeff m hm t ht,mul_right_comm,b,zero_mul] at u
  exact u rfl

include detect C sf in
theorem simple35 (l : Op34 n → ℝ) (x y : (S.block n h i).K)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (ex : S.eig35 i l x) (ey : S.eig35 i l y) :
    ∃ c : ℂ, x = c • y := by
  let f : Line34 S n h := ⟨i,x,nx,l,ex⟩
  let g : Line34 S n h := ⟨i,y,ny,l,ey⟩
  let c := (C sf f).first / (C sf g).first
  refine ⟨c,sub_eq_zero.mp (S.kernel35 C sf detect l _ ?_ ?_)⟩
  · intro j
    rw [Submodule.coe_sub,Submodule.coe_smul,map_sub,map_smul,ex j,ey j,smul_sub,
      smul_comm c]
  intro t ht
  rw [Submodule.coe_sub,Submodule.coe_smul,map_sub,map_smul]
  change scaled31 (f.F - c • g.F) 1 t = _
  rw [scaledDiff35 _ _ _ _ ht (C sf f).cont (C sf g).cont,
    (C sf f).coeff _ one_pos _ ht,(C sf g).coeff _ one_pos _ ht,
    (C sf f).one,(C sf g).one,Complex.ofReal_one,mul_one,mul_one,← mul_assoc,
    show c * (C sf g).first = (C sf f).first from div_mul_cancel₀ _
      (S.nonzero35 C sf detect g rfl)]
  exact sub_self _
end Spectrum34

end Spec

end Estimate
end MX19
