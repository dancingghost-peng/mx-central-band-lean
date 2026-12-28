import Diff35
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

theorem zeroStep35 (a : Forms33 U phase33) [Fact p.Prime] (sf : Squarefree (n*p))
    (f : F ∈ U n h k) (g : G ∈ U n h k) {l t : ℝ} (ef : Eigen33 p F l)
    (eg : Eigen33 p G t) (z : pet32 (μ33 n) F G = 0) (b c : Bool) :
    pet32 (μ33 (n*p)) (dilate31 (next33 b p) F) (dilate31 (next33 c p) G) = 0 := by
  cases b <;> cases c <;> simp only [next33,Bool.false_eq_true,if_false,if_true,dilone33]
  · rw [fixed33 a sf f g,z,mul_zero]
  · rw [← swap33 _ F (dilate31 p G),mixed33 a sf g f eg,star_mul,swap33,z,zero_mul]
  · rw [mixed33 a sf f g ef,z,mul_zero]
  rw [shift33 a sf f g,z,mul_zero]

theorem sameUp35 (a : Forms33 U phase33) (sf : Squarefree (q*r))
    (f : F ∈ U q h k) (g : G ∈ U q h k) {L T : ℕ → ℝ}
    (ef : GoodEigen33 q F L) (eg : GoodEigen33 q G T) (z : pet32 (μ33 q) F G = 0) :
    ∀ d, d ∣ r → ∀ e, e ∣ r → pet32 (μ33 (q*r)) (dilate31 d F) (dilate31 e G) = 0 := by
  refine fullind33 (q:=q) (P:=fun s => ∀ d, d ∣ s → ∀ e, e ∣ s →
    pet32 (μ33 (q*s)) (dilate31 d F) (dilate31 e G) = 0) ?_ ?_ sf
  · intro _ d hd e he
    rwa [Nat.eq_one_of_dvd_one hd,Nat.eq_one_of_dvd_one he,dilone33,dilone33,mul_one]
  intro m p t hp ih d hd e he
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,i,hi,rfl⟩ := divstep33 hp hd
  obtain ⟨c,j,hj,rfl⟩ := divstep33 hp he
  have cp := Nat.coprime_of_squarefree_mul t
  have u := left33 t
  have nz := right_ne_zero_of_mul u.ne_zero
  have l := eigenup33 a (left33 u) f (ne_zero_of_dvd_ne_zero nz hi)
    (cp.of_dvd_left (hi.trans (dvd_mul_left _ _))) (ef p (cp.of_dvd_left (dvd_mul_right _ _)))
  have v := eigenup33 a (left33 u) g (ne_zero_of_dvd_ne_zero nz hj)
    (cp.of_dvd_left (hj.trans (dvd_mul_left _ _))) (eg p (cp.of_dvd_left (dvd_mul_right _ _)))
  rw [← mul_assoc,← dildil33,← dildil33]
  exact zeroStep35 a t (old33 a u f _ hi) (old33 a u g _ hj) l v (ih i hi j hj) b c

theorem sameAt35 (a : Forms33 U phase33) (sf : Squarefree n) (hq : q ∣ n)
    (f : F ∈ U q h k) (g : G ∈ U q h k) {L T : ℕ → ℝ}
    (ef : GoodEigen33 q F L) (eg : GoodEigen33 q G T) (z : pet32 (μ33 q) F G = 0)
    (hd : d ∣ n/q) (he : e ∣ n/q) :
    pet32 (μ33 n) (dilate31 d F) (dilate31 e G) = 0 := by
  have eq := Nat.mul_div_cancel' hq
  have t := sameUp35 a (show Squarefree (q*(n/q)) by rwa [eq]) f g ef eg z d hd e he
  rwa [eq] at t

end Spec

end Estimate
end MX19
