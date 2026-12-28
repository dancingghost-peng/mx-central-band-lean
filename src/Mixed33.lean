import Rep33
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

def phase33 (h : Bool) (k : ℕ) (t : ℂ) : ℂ :=
  if t = 0 then 1 else (t / star t)^(if h then k/2 else 0)
theorem scalephase33 {p : ℕ} (hp : p.Prime) (h : Bool) (k : ℕ) (t : ℂ) :
    phase33 h k (p*t) = phase33 h k t := by
  have e : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  simp [phase33,e,star_mul,mul_comm (starRingEnd ℂ t) (p:ℂ),mul_div_mul_left _ _ e]

def action33 (p : ℕ) [Fact p.Prime] (F : Field31) (z : ℍ) : ℂ :=
  pull33 (dilate31 p F) z + ∑ i : ZMod p, pull33 F (lower33 p i z)
variable {U : CuspSpace32} {J : Factors33} {n p k : ℕ} {h : Bool} {F G : Field31}

theorem point33 (a : Forms33 U phase33) [Fact p.Prime] (sf : Squarefree (n*p))
    (f : F ∈ U n h k) (g : G ∈ U n h k) (z : ℍ) :
    ∑ i, dot33 (dilate31 p F) G (gammaRep33 n p i • z) =
      action33 p F z * star (pull33 G z) := by
  rw [Fintype.sum_option,action33,add_mul,sum_mul]
  congr 1
  · change dot33 _ _ ((1:G33) • z) = _
    rw [one_smul];rfl
  refine Fintype.sum_equiv (perm33 n p) _ _ ?_
  intro i
  obtain ⟨b,hb,t,e⟩ := change33 (Nat.coprime_of_squarefree_mul sf) i z
  rw [dot33,value33 p F e,a.auto (left33 sf) f b hb,
    a.auto (left33 sf) g _ (rep_mem33 _ _ _),← t,scalephase33 Fact.out,star_mul]
  linear_combination pull33 F (lower33 p (perm33 n p i) z) * star (pull33 G z) *
    a.phase h k (hd33 b (lower33 p (perm33 n p i) z))

def Eigen33 (p : ℕ) [Fact p.Prime] (F : Field31) (l : ℝ) :=
  ∀ z : ℍ, action33 p F z = ((Real.sqrt p * l:ℝ):ℂ) * pull33 F z

theorem mixed33 (a : Forms33 U phase33) [Fact p.Prime] (sf : Squarefree (n*p))
    (f : F ∈ U n h k) (g : G ∈ U n h k) {l : ℝ} (he : Eigen33 p F l) :
    pet32 (μ33 (n*p)) (dilate31 p F) G = ((Real.sqrt p * l:ℝ):ℂ) * pet32 (μ33 n) F G := by
  have u := a.go sf Fact.out f
  have v := a.stay sf Fact.out g
  rw [μ33,μ33,Ω33,Ω33,pet33,pet33,unfold33 sf (a.st sf u v) (a.int sf u v),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [point33 a sf f g,he,mul_assoc,dot33]

end Spec

end Estimate
end MX19
