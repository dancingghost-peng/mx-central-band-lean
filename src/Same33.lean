import Gram33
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

variable {U : CuspSpace32} {J : Factors33} {n p k : ℕ} {h : Bool} {F G : Field31}

def GoodEigen33 (n : ℕ) (F : Field31) (E : ℕ → ℝ) :=
  ∀ p [Fact p.Prime], Nat.Coprime n p → Eigen33 p F (E p)

theorem mass33 (a : Forms33 U phase33) (f : F ∈ U n h k)
    {r : ℕ} (sf : Squarefree (n*r)) :
    pet32 (μ33 (n*r)) F F = degree32 r * pet32 (μ33 n) F F := by
  refine fullind33 (q:=n) (P:=fun m => pet32 (μ33 (n*m)) F F =
    degree32 m * pet32 (μ33 n) F F) ?_ ?_ sf
  · simp [degree32]
  intro m p t hp ih
  let _ : Fact p.Prime := ⟨hp⟩
  have up := old33 a (left33 t) f 1 (one_dvd m)
  rw [dilone33] at up
  have sr := t.squarefree_of_dvd (show m*p ∣ n*m*p by rw [mul_assoc];exact dvd_mul_left _ _)
  rw [← mul_assoc,fixed33 a t up up,ih,factor33 hp sr]
  push_cast;ring

theorem oldgram33 (a : Forms33 U phase33) (f : F ∈ U n h k)
    {E : ℕ → ℝ} (eigen : GoodEigen33 n F E) {r : ℕ} (sf : Squarefree (n*r)) :
    ∀ d, d ∣ r → ∀ e, e ∣ r →
    pet32 (μ33 (n*r)) (dilate31 d F) (dilate31 e F) =
    pet32 (μ33 (n*r)) F F * (gram32 (corr31 E) r d e:ℂ) := by
  refine fullind33 (q:=n) (P:=fun m => ∀ d, d ∣ m → ∀ e, e ∣ m →
    pet32 (μ33 (n*m)) (dilate31 d F) (dilate31 e F) =
    pet32 (μ33 (n*m)) F F * (gram32 (corr31 E) m d e:ℂ)) ?_ ?_ sf
  · intro _ d hd e he
    simp [Nat.eq_one_of_dvd_one hd,Nat.eq_one_of_dvd_one he,gram32,dilone33]
  intro m p t hp ih d hd e he
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,i,hi,rfl⟩ := divstep33 hp hd
  obtain ⟨c,j,hj,rfl⟩ := divstep33 hp he
  have sr := t.squarefree_of_dvd (show m*p ∣ n*m*p by rw [mul_assoc];exact dvd_mul_left _ _)
  have cp := Nat.coprime_of_squarefree_mul t
  have u := left33 t
  have v := old33 a u f
  have g := v 1 (one_dvd m)
  rw [dilone33] at g
  have el (d : ℕ) (hd : d ∣ m) : Eigen33 p (dilate31 d F) (E p) :=
    eigenup33 a (left33 u) f (ne_zero_of_dvd_ne_zero (left33 sr).ne_zero hd)
     (cp.of_dvd_left (hd.trans (dvd_mul_left _ _))) (eigen p (cp.of_dvd_left (dvd_mul_right _ _)))
  rw [← mul_assoc,← dildil33,← dildil33,
    primegram33 a t (v i hi) (v j hj) (el i hi) (el j hj),ih i hi j hj,
    fixed33 a t g g,gramstep33 sr hp hi hj,Complex.ofReal_mul,corr31]
  ring

theorem same33 (a : Forms33 U phase33) (f : F ∈ U n h k)
    {E : ℕ → ℝ} (eigen : GoodEigen33 n F E) {r : ℕ} (sf : Squarefree (n*r)) :
    Same32 (μ33 (n*r)) r F E := by
  intro d hd e he
  have u := Nat.dvd_of_mem_divisors hd
  have v := Nat.dvd_of_mem_divisors he
  refine ⟨(int33 _ _ _).mpr (a.int sf (old33 a sf f d u) (old33 a sf f e v)),?_⟩
  rw [local_eq32]
  exact oldgram33 a f eigen sf d u e v

end Spec

end Estimate
end MX19
