import Cover38
import Hol38
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup
open scoped Classical
variable {n d k : ℕ} {h : Bool} {f g : ℍ → ℂ}

structure Chart38 (h : Bool) (k : ℕ) (f : ℍ → ℂ) : Prop where
  cont : Continuous f
  fall : Fall38 f
  osc : ∀ {y : ℝ} (hy : 0 < y), primitiveBound38 (line38 f hy)
  hol : h = true → Hol38 k f
  weight : h = true → ¬(2 ≤ k ∧ Even k) → ∀ z, f z = 0

namespace Chart38

theorem zero (h : Bool) (k : ℕ) : Chart38 h k 0 where
  cont := continuous_const
  fall := ⟨0,fun z => by simp⟩
  osc _ := ⟨0,fun a b => by simp [line38]⟩
  hol _ := Hol38.zero k
  weight _ _ _ := rfl

theorem add (u : Chart38 h k f) (v : Chart38 h k g) : Chart38 h k (f+g) where
  cont := u.cont.add v.cont
  fall := by
    obtain ⟨A,p⟩ := u.fall
    obtain ⟨B,q⟩ := v.fall
    refine ⟨A+B,fun z => ?_⟩
    rw [Pi.add_apply]
    apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) z.im_pos.le).trans
    rw [add_mul]
    exact add_le_add (p _) (q _)
  osc hy := (u.osc hy).add (v.osc hy) (lineCont38 u.cont hy) (lineCont38 v.cont hy)
  hol e := (u.hol e).add (v.hol e)
  weight e w z := by rw [Pi.add_apply,u.weight e w,v.weight e w,zero_add]

theorem smul (u : Chart38 h k f) (c : ℂ) : Chart38 h k (c • f) where
  cont := u.cont.const_smul _
  fall := by
    obtain ⟨A,p⟩ := u.fall
    refine ⟨‖c‖*A,fun z => ?_⟩
    rw [Pi.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (p _) (norm_nonneg _)
  osc hy := (u.osc hy).mul c
  hol e := (u.hol e).smul c
  weight e w z := by rw [Pi.smul_apply,u.weight e w,smul_zero]

theorem affine (u : Chart38 h k f) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Chart38 h k (f ∘ affine38 ha b) where
  cont := u.cont.comp (affineCont38 ha b)
  fall := by
    obtain ⟨A,p⟩ := u.fall
    refine ⟨A/a,fun z => ?_⟩
    rw [Function.comp_apply,le_div_iff₀ ha,mul_assoc,mul_comm z.im a,← affineIm38 ha b]
    exact p _
  osc hy := lineAffine38 ha b hy u.osc
  hol e := (u.hol e).affine ha b
  weight e w z := u.weight e w _

theorem reflect (u : Chart38 false k f) : Chart38 false k (f ∘ rev36) where
  cont := u.cont.comp (by unfold rev36;fun_prop)
  fall := by
    obtain ⟨A,p⟩ := u.fall
    refine ⟨A,fun z => ?_⟩
    have t : (rev36 z).im = z.im := by
      change (rev36 z:ℂ).im = (z:ℂ).im
      rw [revval36]
      simp
    simpa only [Function.comp_apply,t] using p (rev36 z)
  osc := by
    intro y hy
    have e : line38 (f ∘ rev36) hy = fun x => line38 f hy (-1*x+0) := by
      funext x
      simp only [line38,Function.comp_apply,neg_one_mul,add_zero]
      congr 1
      apply UpperHalfPlane.ext
      rw [revval36]
      apply Complex.ext <;> simp [point38]
    rw [e]
    exact (u.osc hy).affine (by norm_num) 0
  hol e := by contradiction
  weight e := by contradiction

end Chart38

end Spec
end Estimate
end MX19
