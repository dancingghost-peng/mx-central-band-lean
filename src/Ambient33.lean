import FlipLaw33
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

abbrev Ambient33 := Bool → ℕ → Submodule ℂ (ℍ → ℂ)
def atLevel33 (R : Ambient33) : CuspSpace32 :=
  fun n h k => {F | pull33 F ∈ R h k ∧ Autom33 n h k (pull33 F)}
structure Regular33 (R : Ambient33) : Prop where
  translate : ∀ {h k f}, f ∈ R h k → ∀ g, Slash33 h k g f ∈ R h k
  scale : ∀ {h k f}, f ∈ R h k → ∀ {d : ℕ} (hd : d ≠ 0), (fun z => f (zoom33 hd z)) ∈ R h k
  lp : ∀ {n}, Squarefree n → ∀ {h k f}, f ∈ R h k → Autom33 n h k f →
    MemLp f 2 (volume.restrict (region33 n))

def planeFn33 (f : ℍ → ℂ) : Field31 :=
  fun x y => if hy : 0 < y then f ⟨⟨x,y⟩,hy⟩ else 0
theorem back33 (f : ℍ → ℂ) : pull33 (planeFn33 f) = f := by
  funext z
  rw [pull33,planeFn33,dif_pos z.im_pos]
  rfl

variable {R : Ambient33} {n p k : ℕ} {h : Bool} {F : Field31}
theorem trmember33 (a : Regular33 R) [Fact p.Prime] (sf : Squarefree (n*p))
    (f : F ∈ atLevel33 R (n*p) h k) :
    ∃ A ∈ atLevel33 R n h k, ∀ z, pull33 A z =
      ∑ i, Slash33 h k (gammaRep33 n p i) (pull33 F) z := by
  let H := fun i => Slash33 h k (gammaRep33 n p i) (pull33 F)
  refine ⟨planeFn33 (fun z => ∑ i, H i z),?_,by rw [back33];intro z;rfl⟩
  change pull33 _ ∈ R h k ∧ Autom33 _ _ _ (pull33 _)
  rw [back33]
  refine ⟨?_,traceauto33 sf f.2⟩
  have m : (∑ i, H i) ∈ R h k := Submodule.sum_mem _ (fun i _ => a.translate f.1 _)
  rw [show (fun z => ∑ i, H i z) = ∑ i, H i from funext (fun z => (Finset.sum_apply z Finset.univ H).symm)]
  exact m

theorem wmember33 (a : Regular33 R) (sf : Squarefree n)
    (f : F ∈ atLevel33 R n h k) :
    ∃ A ∈ atLevel33 R n h k, ∀ z, pull33 F (W33 sf.ne_zero z) =
      phase33 h k z * pull33 A z := by
  let w := fun z : ℍ => star (phase33 h k z) * pull33 F (W33 sf.ne_zero z)
  refine ⟨planeFn33 w,?_,?_⟩
  · change pull33 _ ∈ R h k ∧ Autom33 _ _ _ (pull33 _)
    rw [back33]
    refine ⟨?_,wauto33 sf f.2⟩
    have m := a.scale (a.translate f.1 ModularGroup.S) sf.ne_zero
    have e (z : ℍ) : ModularGroup.S • zoom33 sf.ne_zero z = W33 sf.ne_zero z := by
      apply UpperHalfPlane.ext
      rw [sl33,wcoe33]
      simp [hd33,ModularGroup.S,zoom33]
    have t : (fun z => Slash33 h k ModularGroup.S (pull33 F) (zoom33 sf.ne_zero z)) = w := by
      funext z
      have d : hd33 ModularGroup.S (zoom33 sf.ne_zero z) = (n:ℂ)*z := by
        simp [hd33,ModularGroup.S,zoom33]
      rw [Slash33,e,d,phase_mul33 sf.ne_zero]
    rwa [t] at m
  rw [back33]
  intro z
  dsimp only [w]
  rw [← mul_assoc,unitphase33,one_mul]

theorem cusp33 (a : Regular33 R) : Cusp33 (atLevel33 R) where
  auto _ _ _ _ t := t.2
  lp sf _ _ _ t := a.lp sf t.1 t.2
  linear n h k t c F m := by
    have l : pull33 (combo33 t c F) = ∑ i ∈ t, c i • pull33 (F i) := by
      funext z
      rw [Finset.sum_apply]
      rfl
    change pull33 (combo33 t c F) ∈ R h k ∧ Autom33 n h k (pull33 (combo33 t c F))
    constructor
    · rw [l]
      exact Submodule.sum_mem _ (fun i hi => (R h k).smul_mem _ (m i hi).1)
    intro g hg z
    rw [l,Finset.sum_apply,Finset.sum_apply,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [Pi.smul_apply,Pi.smul_apply,(m i hi).2 g hg]
    exact mul_left_comm _ _ _
  up sf _ _ _ F f b := by
    cases b
    · change dilate31 1 F ∈ _
      rw [dilone33]
      exact ⟨f.1,fun g hg => f.2 g (sub33 (dvd_mul_right _ _) hg)⟩
    have u := right_ne_zero_of_mul sf.ne_zero
    refine ⟨?_,upauto33 u f.2⟩
    simp only [next33,if_true]
    rw [funext (zoomval33 u F)]
    exact a.scale f.1 u
  fricke sf _ _ _ f := wmember33 a sf f
  trace sf _ _ _ f := trmember33 a sf f

end Spec

end Estimate
end MX19
