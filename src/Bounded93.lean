import Final92
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX93
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

structure BC (n : ℕ) (f : ℍ → ℂ) : Prop where
  aut : Autom33 n false 0 f
  cont : Continuous f
  bdd : ∃ M : ℝ, ∀ z, ‖f z‖ ≤ M

variable {f g : ℍ → ℂ}
theorem BC.zero : BC n 0 :=
  ⟨by intro a _ z;simp,continuous_const,0,fun _ => by simp⟩
theorem BC.plus (u : BC n f) (v : BC n g) : BC n (f+g) := by
  obtain ⟨A,a⟩ := u.bdd
  obtain ⟨B,b⟩ := v.bdd
  exact ⟨by intro y hy z; simp only [Pi.add_apply,u.aut y hy,v.aut y hy,mul_add],
    u.cont.add v.cont,A+B,fun z => (norm_add_le _ _).trans (add_le_add (a z) (b z))⟩
theorem BC.scale (u : BC n f) (c : ℂ) : BC n (c • f) := by
  obtain ⟨A,a⟩ := u.bdd
  exact ⟨by intro y hy z;simp only [Pi.smul_apply,u.aut y hy,smul_eq_mul];ring,
    continuous_const.smul u.cont,‖c‖*A,fun z => by rw [Pi.smul_apply,norm_smul];gcongr;apply a⟩
theorem bounded_probe (p : Probe n) : BC n p.f := by
  obtain ⟨M,h⟩ := p.bound
  exact ⟨p.auto,p.cont,M,fun z => (le_add_of_nonneg_right (norm_nonneg _)).trans (h z)⟩
def nice (n : ℕ) : Submodule ℂ (H n) where
  carrier := {x | ∃ f, BC n f ∧ (x : ℍ → ℂ) =ᵐ[area43 n] f}
  zero_mem' := ⟨_,BC.zero,Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro _ _ ⟨f,h,u⟩ ⟨g,j,v⟩
    exact ⟨_,h.plus j,(Lp.coeFn_add _ _).trans (u.add v)⟩
  smul_mem' := by
    rintro c _ ⟨f,h,u⟩
    refine ⟨_,h.scale c,(Lp.coeFn_smul _ _).trans ?_⟩
    filter_upwards [u] with z e
    simp only [Pi.smul_apply,e]

theorem dense_nice (sf : Squarefree n) : Dense (nice n : Set (H n)) := by
  let R := (nice n).topologicalClosure
  let : CompleteSpace R := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have a : Rᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x h
    apply MX92.separates sf
    intro p
    exact h p.value (Submodule.le_topologicalClosure _ ⟨p.f,bounded_probe p,p.val2.coeFn_toLp⟩)
  have v : R = ⊤ := R.orthogonal_eq_bot_iff.mp a
  intro x
  change x ∈ R
  rw [v];trivial
end MX93
