import Trace44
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
/-- A classical eigenline, in the unitary realization, without choosing its scale. -/
structure Eigenline44 (n : ℕ) (h : Bool) (k : ℕ) (F : Field31) (L : ℕ → ℝ) : Prop where
  prim : New33 U39 n h k F
  nonzero : pull33 F ≠ 0
  good : GoodEigen33 n F L
  bad : ∀ p [Fact p.Prime], p ∣ n → ∀ z,
    lowerSum35 p F z = ((Real.sqrt p*L p : ℝ):ℂ)*pull33 F z

theorem Source41.line44 {ν : ℝ} {L : ℕ → ℝ}
    (s : Source41 n h k ν F L) : Eigenline44 n h k F L :=
  ⟨s.fresh,s.nonzero44,s.good,s.bad⟩

/-- Geometric inputs for one form at a time. The operator acts on a
complex realization of degree-(k-1) cohomology. -/
structure Deligne44 where
  geometric : ∀ (_p _k d : ℕ), Module.End ℂ (Fin d → ℂ) → Prop
  realize : ∀ {n k : ℕ} {F : Field31} {L : ℕ → ℝ},
    Squarefree n → 2 ≤ k → Even k → Eigenline44 n true k F L →
    arith41 F k 1 ≠ 0 → ∀ {p : ℕ}, p.Prime → ¬ p ∣ n →
    ∃ (d : ℕ) (U : Module.End ℂ (Fin d → ℂ)) (c : ℂ),
      geometric p k d U ∧ U.HasEigenvalue c ∧
      c^2 + (p:ℂ)^(k-1) = (arith41 F k p / arith41 F k 1) * c
  weil : ∀ {p k d : ℕ} {U : Module.End ℂ (Fin d → ℂ)} {c : ℂ},
    p.Prime → 2 ≤ k → geometric p k d U → U.HasEigenvalue c →
    ‖c‖^2 = (p:ℝ)^(k-1)

theorem Deligne44.slot (D : Deligne44) (sf : Squarefree n) (hk : 2 ≤ k) (ev : Even k)
    (hp : p.Prime) (v : ¬ p ∣ n) (a : traces44 n k p) :
    ∃ c : ℂ, ‖c‖ = scale41 k p ∧ c^2 + (p:ℂ)^(k-1) = a.val * c := by
  obtain ⟨F,ν,L,s,e⟩ := a.property
  obtain ⟨d,U,c,g,hc,t⟩ := D.realize sf hk ev s.line44 (s.arith hp).1 hp v
  refine ⟨c,?_,by rw [← e]; exact t⟩
  have h := D.weil hp hk g hc
  have r : scale41 k p ^ 2 = (p:ℝ)^(k-1) := by exact_mod_cast scaleSq41 hk hp
  have b : 0 ≤ scale41 k p := by unfold scale41; positivity
  nlinarith [norm_nonneg c]

def diag44 (d : ℕ) (c : Fin d → ℂ) : Module.End ℂ (Fin d → ℂ) where
  toFun y i := c i * y i
  map_add' _ _ := by funext; simp [mul_add]
  map_smul' _ _ := by funext; simp [mul_left_comm]

theorem pureDiag44 {d : ℕ} {c : Fin d → ℂ} {A : ℝ} (b : ∀ i, ‖c i‖ = A)
    (y : Fin d → ℂ) (z : ℂ) (ne : y ≠ 0) (e : diag44 d c y = z • y) : ‖z‖ = A := by
  obtain ⟨i,m⟩ : ∃ i, y i ≠ 0 := by by_contra! h; exact ne (funext h)
  have h : c i * y i = z * y i := congrFun e i
  rw [← mul_right_cancel₀ m h,b]

theorem diagReal44 {d : ℕ} (c : Fin d → ℂ) (i : Fin d) (a b : ℂ)
    (t : (c i)^2 + b = a * c i) :
    ∃ y, y ≠ 0 ∧ diag44 d c (diag44 d c y) + b • y = a • diag44 d c y := by
  let y := fun j : Fin d => if j = i then (1:ℂ) else 0
  refine ⟨y,fun z => by simpa [y] using congrFun z i,?_⟩
  funext j
  by_cases h : j = i
  · subst j
    simpa [diag44,y,sq] using t
  simp [diag44,y,h]

def Deligne44.cohom (D : Deligne44) (base : Valence43) (sf : Squarefree n)
    (hk : 2 ≤ k) (ev : Even k) (hp : p.Prime) (v : ¬ p ∣ n) : Cohom41 n k p := by
  let J := traces44 n k p
  letI : Fintype J := (finiteTraces44 base sf k hp v).fintype
  let d := Fintype.card J
  let e : Fin d ≃ J := (Fintype.equivFin J).symm
  let c := fun i => (D.slot sf hk ev hp v (e i)).choose
  have t := fun i => (D.slot sf hk ev hp v (e i)).choose_spec
  refine ⟨d,diag44 d c,pureDiag44 (fun i => (t i).1),?_⟩
  intro ν F L s
  let a : J := ⟨_,F,ν,L,s,rfl⟩
  apply diagReal44 c (e.symm a)
  have r : c (e.symm a)^2 + (p:ℂ)^(k-1) = (e (e.symm a)).val * c (e.symm a) :=
    (t (e.symm a)).2
  rw [e.apply_symm_apply] at r
  exact r

end Spec
end Estimate
end MX19
