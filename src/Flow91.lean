import Ambient91
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {C r : ℝ}
/-- Velocities are measured before integration. Only graph vectors of smooth
tests have to be differentiated along a path. -/
structure Flow (n : ℕ) (C r : ℝ) where
  v : ℝ → Triple n →L[ℂ] H n
  cont : ∀ x, ContinuousOn (fun t => v t x) (uIcc 0 r)
  size : ∀ t ∈ uIcc 0 r, ∀ x, ‖v t x‖ ≤ C * ‖x‖

namespace Flow
def disp (d : Flow n C r) : Triple n →ₗ[ℂ] H n where
  toFun x := ∫ t in (0:ℝ)..r, d.v t x
  map_add' x y := by
    simp only [map_add]
    rw [intervalIntegral.integral_add ((d.cont x).intervalIntegrable)
      ((d.cont y).intervalIntegrable)]
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply]
    rw [intervalIntegral.integral_smul]

theorem dist_bound (d : Flow n C r) (x : Triple n) :
    ‖d.disp x‖ ≤ C * |r| * ‖x‖ := by
  change ‖∫ t in (0:ℝ)..r, d.v t x‖ ≤ _
  simpa only [sub_zero,mul_right_comm C ‖x‖] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=r)
      (f:=fun t => d.v t x) (fun t ht => d.size t (uIoc_subset_uIcc ht) x))

def T (d : Flow n C r) : Triple n →L[ℂ] H n :=
  d.disp.mkContinuous (C*|r|) d.dist_bound

def Path (d : Flow n C r) (p : Probe n) (F : ℝ → H n) :=
  ∀ t ∈ uIcc 0 r, HasDerivAt F (d.v t p.graph) t

theorem fundamental (d : Flow n C r) (p : Probe n) (F : ℝ → H n) (e : d.Path p F) :
    d.T p.graph = F r - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt e (d.cont _).intervalIntegrable
end Flow

theorem closure_eq (A B : Triple n →L[ℂ] H n) (h : ∀ p : Probe n, A p.graph = B p.graph)
    (u : W n) : A u.val = B u.val := by
  have v : graphSpace n ≤ (A-B).ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ (A-B).isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact sub_eq_zero.mpr (h p)
  exact sub_eq_zero.mp (v u.property)

def fst (n : ℕ) : Triple n →L[ℂ] H n := PiLp.proj 2 (fun _ : Fin 3 => H n) 0

structure CuspFlow {n : ℕ} (sf : Squarefree n) (a : ℍ → ℝ) (C : ℝ) where
  pos : 0 < C
  flow : Flow n C 1
  invHeight : H n →L[ℂ] H n
  mean : H n →L[ℂ] H n
  inv : ∀ x, ∀ᵐ z ∂area43 n, (a z : ℂ) * invHeight x z = x z
  period : ∀ s, mean (embed43 sf false 0 s) = 0
  translate : ∀ p : Probe n, ∃ F, flow.Path p F ∧
    invHeight (F 1 - F 0) = p.value - mean p.value

namespace CuspFlow
variable {a : ℍ → ℝ} (d : CuspFlow sf a C)
theorem mean_zero (d : CuspFlow sf a C) (x : H n) (h : x ∈ cuspK43 sf) : d.mean x = 0 := by
  have sub : cuspK43 sf ≤ d.mean.ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ d.mean.isClosed_ker
    rintro _ ⟨p,rfl⟩
    exact d.period _
  exact sub h

theorem represent (d : CuspFlow sf a C) (u : W n) (h : J n u ∈ cuspK43 sf) :
    d.invHeight (d.flow.T u.val) = J n u := by
  have k : d.invHeight (d.flow.T u.val) = J n u - d.mean (J n u) := by
    apply closure_eq (d.invHeight.comp d.flow.T) ((fst n) - d.mean.comp (fst n)) _ u
    intro p
    obtain ⟨F,e,q⟩ := d.translate p
    exact (congrArg d.invHeight (d.flow.fundamental p F e)).trans q
  rw [k,d.mean_zero _ h,sub_zero]

theorem pay (d : CuspFlow sf a C) (u : W n) (h : J n u ∈ cuspK43 sf)
    (b : ‖u‖ ≤ 1) : Integrable (mass43 (J n u) a) (area43 n) ∧
    (∫ z, mass43 (J n u) a z ∂area43 n) ≤ C^2 := by
  let x := d.flow.T u.val
  have e : (fun z => ‖x z‖^2) =ᵐ[area43 n] mass43 (J n u) a := by
    have v := d.inv x
    rw [show d.invHeight x = J n u from d.represent u h] at v
    filter_upwards [v] with z hz
    rw [←hz,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mass43,mul_pow]
  have m : MemLp (x : ℍ → ℂ) (↑(2:ℕ) : ℝ≥0∞) (area43 n) := by
    simpa using Lp.memLp x
  refine ⟨(m.integrable_norm_pow (by decide)).congr e,?_⟩
  rw [←integral_congr_ae e,error43 (x:=x) EventuallyEq.rfl]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (d.flow.dist_bound u.val).trans (by
    rw [abs_one,mul_one]
    exact mul_le_of_le_one_right d.pos.le b)
end CuspFlow
end MX91
