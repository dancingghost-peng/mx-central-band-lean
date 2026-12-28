import Data39
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Spectrum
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

open Module Module.End
abbrev area43 (n : ℕ) := (volume:Measure ℍ).restrict (region33 n)
abbrev L43 (n : ℕ) := Lp ℂ 2 (area43 n)

/-- Only functions on the open half-plane. No degrees of freedom below the axis. -/
def sections43 (n : ℕ) (h : Bool) (k : ℕ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | f ∈ cusp38 h k ∧ Autom33 n h k f}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ _ => by simp⟩
  add_mem' := by
    intro f g a b
    refine ⟨Submodule.add_mem _ a.1 b.1,fun u hu z => ?_⟩
    simp only [Pi.add_apply,a.2 u hu,b.2 u hu,mul_add]
  smul_mem' := by
    intro c f a
    refine ⟨Submodule.smul_mem _ c a.1,fun u hu z => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,a.2 u hu,mul_left_comm]

theorem square43 (sf : Squarefree n) (v : sections43 n h k) :
    MemLp v.val 2 (area43 n) := regular38.lp sf v.property.1 v.property.2

def embed43 (sf : Squarefree n) (h : Bool) (k : ℕ) :
    sections43 n h k →ₗ[ℂ] L43 n where
  toFun v := (square43 sf v).toLp v.val
  map_add' x y := by
    apply Lp.ext
    exact (square43 sf (x+y)).coeFn_toLp.trans ((Lp.coeFn_add _ _).trans
      (((square43 sf x).coeFn_toLp).add ((square43 sf y).coeFn_toLp))).symm
  map_smul' c x := by
    apply Lp.ext
    refine (square43 sf (c • x)).coeFn_toLp.trans (EventuallyEq.symm ?_)
    refine (Lp.coeFn_smul c _).trans ?_
    filter_upwards [(square43 sf x).coeFn_toLp] with z hz
    exact congrArg (fun y : ℂ => c • y) hz

def Represents43 (x : L43 n) (F : Field31) : Prop :=
  (x : ℍ → ℂ) =ᵐ[area43 n] pull33 F

theorem embed43_rep (sf : Squarefree n) (v : sections43 n h k) :
    Represents43 (embed43 sf h k v) (planeFn33 v.val) := by
  rw [Represents43,back33]
  exact (square43 sf v).coeFn_toLp

theorem lift43 (_sf : Squarefree n) (v : sections43 n h k) :
    planeFn33 v.val ∈ finiteLevels38 n h k := by
  rw [finiteEq38,levelsEq38]
  change pull33 (planeFn33 v.val) ∈ sections43 n h k
  rw [back33];exact v.property

theorem gram43 {x y : L43 n} (a : Represents43 x F) (b : Represents43 y G) :
    pet32 (μ33 n) F G = ⟪y,x⟫ := by
  rw [μ33,Ω33,pet33,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a,b] with z hz hw
  rw [hz,hw]
  rfl

theorem error43 {x : L43 n} {p : ℍ → ℂ} (a : (x : ℍ → ℂ) =ᵐ[area43 n] p) :
    (∫ z in region33 n, ‖p z‖^2) = ‖x‖^2 := by
  apply Complex.ofReal_injective
  have h : ⟪x,x⟫ = (‖x‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [← integral_complex_ofReal,Complex.ofReal_pow,← h,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a] with z hz
  rw [hz,Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (p z)).symm

abbrev cuspK43 (sf : Squarefree n) :=
  (LinearMap.range (embed43 sf false 0)).topologicalClosure

theorem cuspClosed43 (sf : Squarefree n) : IsClosed (cuspK43 sf : Set (L43 n)) :=
  isClosed_closure

instance cuspComplete43 (sf : Squarefree n) : CompleteSpace (cuspK43 sf) :=
  (cuspClosed43 sf).completeSpace_coe

end Spec
end Estimate
end MX19
