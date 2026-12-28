import Space33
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

theorem fixed33 (a : Forms33 U J) [Fact p.Prime] (sf : Squarefree (n*p))
    (f : F ∈ U n h k) (g : G ∈ U n h k) :
    pet32 (μ33 (n*p)) F G = ((p:ℂ)+1) * pet32 (μ33 n) F G := by
  have hp := Fact.out (p:=p.Prime)
  rw [μ33,μ33,Ω33,Ω33,pet33,pet33]
  exact raise33 sf (a.st (left33 sf) f g) (a.int sf (a.stay sf hp f) (a.stay sf hp g))

theorem shift33 (a : Forms33 U J) [Fact p.Prime] (sf : Squarefree (n*p))
    (f : F ∈ U n h k) (g : G ∈ U n h k) :
    pet32 (μ33 (n*p)) (dilate31 p F) (dilate31 p G) = ((p:ℂ)+1) * pet32 (μ33 n) F G := by
  have hp := Fact.out (p:=p.Prime)
  obtain ⟨A,hA,eA⟩ := a.fricke (left33 sf) f
  obtain ⟨B,hB,eB⟩ := a.fricke (left33 sf) g
  have t := fixed33 a sf hA hB
  rw [μ33,μ33,Ω33,Ω33,pet33,pet33] at t ⊢
  rw [flip33 sf (a.st sf (a.go sf hp f) (a.go sf hp g)),flip33 (left33 sf) (a.st (left33 sf) f g)]
  have e (z : ℍ) : dot33 F G (W33 (left33 sf).ne_zero z) = dot33 A B z := by
    rw [dot33,dot33,eA,eB,star_mul]
    linear_combination pull33 A z * star (pull33 B z) * a.phase h k (z:ℂ)
  have e' (z : ℍ) : dot33 (dilate31 p F) (dilate31 p G) (W33 sf.ne_zero z) = dot33 A B z := by
    rw [dot33,scaleW33 sf,scaleW33 sf];exact e z
  simp_rw [e,e']
  exact t

theorem adj33 (a : Forms33 U J) [Fact p.Prime] (sf : Squarefree (n*p))
    (g : G ∈ U (n*p) h k) :
    ∃ H ∈ U n h k, ∀ F ∈ U n h k, pet32 (μ33 (n*p)) F G = pet32 (μ33 n) F H := by
  obtain ⟨H,hH,eH⟩ := a.trace sf g
  refine ⟨H,hH,?_⟩
  intro F f
  have up := a.stay sf (Fact.out (p:=p.Prime)) f
  rw [μ33,μ33,Ω33,Ω33,pet33,pet33,unfold33 sf (a.st sf up g) (a.int sf up g)]
  apply integral_congr_ae
  filter_upwards with z
  rw [dot33,eH,star_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [dot33,a.auto (left33 sf) f _ (rep_mem33 n p i),star_mul,star_star]
  ring

theorem down33 (a : Forms33 U J) [Fact p.Prime] (sf : Squarefree (n*p))
    (g : G ∈ U (n*p) h k) (b : Bool) :
    ∃ H ∈ U n h k, ∀ F ∈ U n h k,
      pet32 (μ33 (n*p)) (dilate31 (next33 b p) F) G = pet32 (μ33 n) F H := by
  cases b
  · simpa only [next33,Bool.false_eq_true,if_false,dilone33] using adj33 a sf g
  obtain ⟨B,hB,eB⟩ := a.fricke sf g
  obtain ⟨C,hC,eC⟩ := adj33 a sf hB
  obtain ⟨H,hH,eH⟩ := a.fricke (left33 sf) hC
  refine ⟨H,hH,?_⟩
  intro F f
  obtain ⟨A,hA,eA⟩ := a.fricke (left33 sf) f
  have t := eC A hA
  change pet32 _ (dilate31 p F) _ = _
  rw [μ33,μ33,Ω33,Ω33,pet33,pet33] at t ⊢
  rw [flip33 sf (a.st sf (a.go sf Fact.out f) g)]
  rw [flip33 (left33 sf) (a.st (left33 sf) hA hC)] at t
  refine Eq.trans ?_ (t.trans ?_)
  · apply integral_congr_ae
    filter_upwards with z
    rw [dot33,dot33,scaleW33 sf,eA,eB,star_mul]
    linear_combination pull33 A z * star (pull33 B z) * a.phase h k (z:ℂ)
  apply integral_congr_ae
  filter_upwards with z
  have u := eA (W33 (left33 sf).ne_zero z)
  rw [wtwice33] at u
  rw [dot33,dot33,eH,star_mul,u,a.symm (left33 sf) h k z]
  ring
end Spec

end Estimate
end MX19
