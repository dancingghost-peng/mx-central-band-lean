import Width38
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

/- Finite chart criterion. The width and offset are fixed for the entire
   chart and may depend on its representative. -/
structure FiniteCusps38 (n : ℕ) (h : Bool) (k : ℕ) (f : ℍ → ℂ) : Prop where
  auto : Autom33 n h k f
  cont : Continuous f
  hol : h = true → Hol38 k f
  weight : h = true → ¬(2 ≤ k ∧ Even k) → ∀ z, f z = 0
  charts : ∃ t : Set G33, t.Finite ∧ (∀ a : G33, ∃ b ∈ t, a*b⁻¹ ∈ Gamma0 n) ∧
    ∀ b ∈ t, ∃ (w : ℝ) (hw : 0 < w) (r : ℝ), Width38 (Slash33 h k b f ∘ affine38 hw r)

theorem finiteCusps38 (sf : Squarefree n) :
    FiniteCusps38 n h k f ↔ AtCusps38 n h k f := by
  constructor
  · intro u
    obtain ⟨t,_,cover,p⟩ := u.charts
    have test (a : G33) : tail38 (Slash33 h k a f) ∧
        ∀ {y : ℝ} (hy : 0 < y), primitiveBound38 (line38 (Slash33 h k a f) hy) := by
      obtain ⟨b,hb,e⟩ := cover a
      obtain ⟨w,hw,r,m⟩ := p b hb
      rw [translateEq38 u.auto e]
      exact Width38.back (contSlash38 u.cont h k b) hw r m
    refine ⟨u.auto,u.cont,fun a => (test a).1,?_,u.hol,u.weight⟩
    intro a y hy
    simpa only [zero_add] using noMode38
      (lineCont38 (contSlash38 u.cont h k a) hy) (atCusp38 u.auto a hy) ((test a).2 hy) 0
  intro v
  obtain ⟨t,b,c⟩ := reps38 sf
  exact ⟨v.auto,v.cont,v.hol,v.weight,t,b,c,fun a _ =>
    ⟨n,by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero,0,width38 sf v a⟩⟩

def finiteLevels38 : CuspSpace32 := fun n h k =>
  if Squarefree n then {F | FiniteCusps38 n h k (pull33 F)} else atLevel33 cusp38 n h k

theorem finiteEq38 : finiteLevels38 = levels38 := by
  funext n h k
  unfold finiteLevels38 levels38
  split
  · rename_i sf
    exact Set.ext (fun _ => finiteCusps38 sf)
  rfl

def standard38 (V : Resolution34 finiteLevels38) : Resolution34 levels38 :=
  finiteEq38 ▸ V

end Spec
end Estimate
end MX19
