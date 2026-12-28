import Classics43
import Mathlib.Analysis.InnerProductSpace.PiL2
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

abbrev H (n : ℕ) := L43 n
abbrev Triple (n : ℕ) := PiLp 2 (fun _ : Fin 3 => H n)

def grad (v : ℂ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  z.im * (⟨partial37 v (coord37 f Complex.re) z,partial37 v (coord37 f Complex.im) z⟩ : ℂ)
def lap (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ⟨laplace37 (coord37 f Complex.re) z,laplace37 (coord37 f Complex.im) z⟩

/-- Smooth compactly supported tests on the quotient, lifted to the plane.
The two gradient components are in an orthonormal hyperbolic frame. -/
structure Probe (n : ℕ) where
  f : ℍ → ℂ
  auto : Autom33 n false 0 f
  cont : Continuous f
  smooth : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ ∞ (coord37 f Complex.re) z ∧
    ContDiffAt ℝ ∞ (coord37 f Complex.im) z
  supp : ∃ K : Set ℍ, IsCompact K ∧ ∀ z, f z ≠ 0 → ∃ g ∈ Gamma0 n, g • z ∈ K
  lauto : Autom33 n false 0 (lap f)
  lcont : Continuous (lap f)
  bound : ∃ M : ℝ, ∀ z, ‖f z‖ + ‖lap f z‖ ≤ M
  val2 : MemLp f 2 (area43 n)
  dx2 : MemLp (grad 1 f) 2 (area43 n)
  dy2 : MemLp (grad Complex.I f) 2 (area43 n)
  lap2 : MemLp (lap f) 2 (area43 n)

namespace Probe
def value (p : Probe n) := p.val2.toLp p.f
def delta (p : Probe n) := p.lap2.toLp (lap p.f)
def graph (p : Probe n) : Triple n :=
  WithLp.toLp 2 ![p.value,p.dx2.toLp _,p.dy2.toLp _]
def rhs (p : Probe n) := p.value + p.delta
def shifted (p : Probe n) : ℍ → ℂ := p.f + lap p.f
theorem rhs_ae (p : Probe n) : (p.rhs : ℍ → ℂ) =ᵐ[area43 n] p.shifted :=
  (Lp.coeFn_add _ _).trans (p.val2.coeFn_toLp.add p.lap2.coeFn_toLp)
theorem stable (p : Probe n) : Autom33 n false 0 p.shifted := by
  intro g hg z
  simp only [shifted,Pi.add_apply,p.auto g hg,p.lauto g hg,mul_add]
end Probe

def graphSpace (n : ℕ) : Submodule ℂ (Triple n) :=
  (Submodule.span ℂ (Set.range (@Probe.graph n))).topologicalClosure
abbrev W (n : ℕ) := ↥(graphSpace n)
instance complete (n : ℕ) : CompleteSpace (W n) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def J (n : ℕ) : W n →L[ℂ] H n :=
  (PiLp.proj 2 (fun _ : Fin 3 => H n) 0).comp (graphSpace n).subtypeL

def test (p : Probe n) : W n :=
  ⟨p.graph,Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self _))⟩

theorem test_value (p : Probe n) : J n (test p) = p.value := rfl
theorem energy (u : W n) :
    ‖u‖^2 = ‖J n u‖^2 + ‖u.val 1‖^2 + ‖u.val 2‖^2 := by
  change ‖u.val‖^2 = ‖u.val 0‖^2 + _ + _
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three]

theorem contract (u : W n) : ‖J n u‖ ≤ ‖u‖ := by
  nlinarith [energy u,norm_nonneg u,sq_nonneg ‖u.val 1‖,sq_nonneg ‖u.val 2‖]

theorem test_total {v : Triple n} (b : ∀ p : Probe n, ⟪p.graph,v⟫ = 0)
    (u : W n) : ⟪u.val,v⟫ = 0 := by
  let Z := (Submodule.span ℂ ({v} : Set (Triple n)))ᗮ
  have sub : graphSpace n ≤ Z := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (b p)
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (sub u.property)

def Parts (n : ℕ) := ∀ p q : Probe n, ⟪p.graph,q.graph⟫ = ⟪p.rhs,q.value⟫
def Weak (u : H n) (l : ℝ) := ∀ p : Probe n, ⟪p.delta,u⟫ = (l:ℂ)*⟪p.value,u⟫

theorem parts (a : Parts n) (p : Probe n) (u : W n) :
    ⟪test p,u⟫ = ⟪p.rhs,J n u⟫ := by
  let v : Triple n := WithLp.toLp 2 ![p.rhs,0,0]
  have hv (w : Triple n) : ⟪v,w⟫ = ⟪p.rhs,w 0⟫ := by
    simp [v,PiLp.inner_apply,Fin.sum_univ_three]
  have e := test_total (v:=p.graph-v) (fun q => by
    rw [inner_sub_right,sub_eq_zero,← inner_conj_symm,← inner_conj_symm q.graph v,hv,a]
    try rfl) u
  rw [inner_sub_right,sub_eq_zero] at e
  change ⟪p.graph,u.val⟫ = ⟪p.rhs,u.val 0⟫
  rw [←hv,←inner_conj_symm,e,inner_conj_symm]

theorem inject (a : Parts n) : Function.Injective (J n) := by
  apply (injective_iff_map_eq_zero (J n)).mpr
  intro u hu
  have z := test_total (v:=u.val) (fun p => by
    change ⟪test p,u⟫ = _
    rw [parts a,hu,inner_zero_right]) u
  exact Subtype.ext (inner_self_eq_zero.mp z)
end MX91
