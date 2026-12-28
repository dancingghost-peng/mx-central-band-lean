import Final94
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX95
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n} {l y : ℝ} {f : ℍ → ℂ}
open MX90

attribute [local irreducible] code32 origin32 key32
variable {s : Seeds32} {G : Field31}

/-- Only a single global complete basis is extracted from the old trace input.
Its real parameter restriction is explicit in Modes31.admissible. -/
theorem has_table (r : Articles) : ∃ s, Ready42 s := by
  obtain ⟨s,u,_⟩ := r.bk 1 squarefree_one
  exact ⟨s,u⟩

theorem captured (t : Ready42 s) (sf : Squarefree n)
    (a : G ∈ U39 n false 0) (u : Eigen37 l (pull33 G)) (p : 0 < l)
    (ne : pull33 G ≠ 0) :
    ∃ i, s.live32 n false i ∧ 1/4 + (Tab s n false).ν i = l := by
  obtain ⟨x,hx⟩ : ∃ z, pull33 G z ≠ 0 := by
    by_contra! b;exact ne (funext b)
  have v := u.live x hx
  by_contra! b
  apply ne
  apply vanish36 (cusp33 regular38).forms sf a (reg38.cont _ a.1)
  apply t.basis.total n sf false 0 G a
  intro i hi
  obtain ⟨z,hz⟩ := actual t sf hi.1
  have d := (t.cusp sf i hi.1).2
  have q := d.live z hz
  obtain ⟨r,hr,_,m⟩ := separated37 q v (b i hi.1)
  have c : -(7/64:ℝ)^2 ≤ (Tab s n false).ν i := (Tab s n false).admissible i hi.1
  have a' := t.basis.member n sf false 0 i hi
  exact radialOrth36 regular38 reg38 sf a' a
    (d.mean q (show 0 < 1/4 + (Tab s n false).ν i by linarith) (reg38.cont _ a'.1) hr)
    (u.mean v p (reg38.cont _ a.1) hr) m

theorem bound_on_cusp (t : Ready42 s) (sf : Squarefree n)
    (a : G ∈ U39 n false 0) (u : Eigen37 l (pull33 G)) (p : 0 < l)
    (ne : pull33 G ≠ 0) : 975/4096 ≤ l := by
  obtain ⟨i,h,r⟩ := captured t sf a u p ne
  have c : -(7/64:ℝ)^2 ≤ (Tab s n false).ν i := (Tab s n false).admissible i h
  linarith

theorem from_regular (t : Ready42 s) (sf : Squarefree n)
    (h : Regular43 n l f) (ne : f≠0) (p : 0 < l) : 975/4096 ≤ l := by
  have g : planeFn33 f ∈ U39 n false 0 := by
    change pull33 (planeFn33 f) ∈ sections43 n false 0
    rw [back33]
    exact ⟨h.atCusps.mem sf,h.auto⟩
  apply bound_on_cusp t sf g _ p
  · rwa [back33]
  rw [back33];exact h.equation

theorem positive {g : ℂ → ℝ} (e : PDE37 l g) : PositiveDerivatives43 l g := by
  intro z p
  obtain ⟨h,j⟩ := e z p
  exact ⟨h,by unfold laplace37 at j;linarith⟩

theorem cusp (t : Ready42 s) (sf : Squarefree n) (h : Exceptional n l f)
    (v : ZeroModes n f) : 975/4096 ≤ l := by
  obtain ⟨a,m,c,d,e,p,_⟩ := h
  exact from_regular t sf ⟨a,c,MX94.decay sf a m c e v,v,positive e.1,positive e.2⟩ d p
end MX95
