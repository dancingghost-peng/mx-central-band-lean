import Affine38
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

/- Complex differentiability is imposed after undoing the unitary weight. -/
def Hol38 (k : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, (∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z) ∧
    ∀ z : ℍ, f z = (z.im:ℂ)^(k/2)*F z

theorem Hol38.zero (k : ℕ) : Hol38 k 0 :=
  ⟨fun _ => 0, fun _ _ => differentiableAt_const _, fun z => by simp⟩

theorem Hol38.add (u : Hol38 k f) (v : Hol38 k g) : Hol38 k (f+g) := by
  obtain ⟨F,dF,t⟩ := u
  obtain ⟨G,dG,r⟩ := v
  exact ⟨F+G,fun z hz => (dF z hz).add (dG z hz),fun z => by
    rw [Pi.add_apply,Pi.add_apply,t,r,mul_add]⟩

theorem Hol38.smul (u : Hol38 k f) (c : ℂ) : Hol38 k (c • f) := by
  obtain ⟨F,dF,t⟩ := u
  refine ⟨fun z => c * F z,fun z hz => (dF z hz).const_mul c,fun z => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,t]
  ring

theorem Hol38.affine (u : Hol38 k f) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Hol38 k (f ∘ affine38 ha b) := by
  obtain ⟨F,dF,t⟩ := u
  let r := fun z : ℂ => (a:ℂ)*z+b
  refine ⟨fun z => (a:ℂ)^(k/2)*F (r z),fun z hz => ?_,fun z => ?_⟩
  · have eq : 0 < (r z).im := by simpa [r] using mul_pos ha hz
    have e : DifferentiableAt ℂ r z := by unfold r;fun_prop
    exact ((dF _ eq).comp z e).const_mul _
  rw [Function.comp_apply,t,affineIm38,Complex.ofReal_mul,mul_pow]
  change _ * F (r z) = _
  ring

theorem lineAffine38 {y a : ℝ} (ha : 0 < a) (b : ℝ) (hy : 0 < y)
    (v : ∀ {t : ℝ} (ht : 0 < t), primitiveBound38 (line38 f ht)) :
    primitiveBound38 (line38 (f ∘ affine38 ha b) hy) := by
  have eq : line38 (f ∘ affine38 ha b) hy =
      (fun x => line38 f (mul_pos ha hy) (a*x+b)) := by
    funext x
    rw [line38,line38,Function.comp_apply,affinePoint38]
  rw [eq]
  exact (v _).affine ha.ne' b

end Spec
end Estimate
end MX19
