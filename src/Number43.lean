import Maass43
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
abbrev AllEnergy43 := ∀ n, ∀ sf : Squarefree n, Energy43 sf

def present43 (A : AllEnergy43) (n : ℕ) (sf : Squarefree n) : Set ℝ :=
  {u | (A n sf).W u ≠ ⊥}

theorem enumerate43 (A : AllEnergy43) (K : Kim43) :
    ∃ ν : ℕ → ℝ, Function.Injective ν ∧
      ∀ n, ∀ sf : Squarefree n, ∀ u, (A n sf).W u ≠ ⊥ → u ∈ Set.range ν := by
  have c (n) (sf : Squarefree n) : (present43 A n sf).Countable := by
    have h := Set.countable_iUnion (fun j : ℕ => ((A n sf).finite K (j:ℝ)).countable)
    apply h.mono
    intro u p
    obtain ⟨j,hj⟩ := exists_nat_gt (|u|+1)
    exact mem_iUnion.mpr ⟨j,p,by nlinarith [le_abs_self u,abs_nonneg u]⟩
  obtain ⟨ν,d,r⟩ := number43 (Set.countable_iUnion fun n =>
    Set.countable_iUnion fun sf : Squarefree n => c n sf)
  exact ⟨ν,d,fun n sf u h => r (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨sf,h⟩⟩)⟩

structure Directory43 where
  A : AllEnergy43
  hol : Valence43
  gap : Kim43
  ν : ℕ → ℝ
  inj : Function.Injective ν
  cover : ∀ n, ∀ sf : Squarefree n, ∀ u, (A n sf).W u ≠ ⊥ → u ∈ Set.range ν

def numbered43 (A : AllEnergy43) (K : Kim43) (v : Valence43) : Directory43 :=
  ⟨A,v,K,(enumerate43 A K).choose,(enumerate43 A K).choose_spec.1,
    (enumerate43 A K).choose_spec.2⟩

namespace Directory43
variable (d : Directory43)

def E (n : ℕ) (h : Bool) (i : ℕ) : Basis39 n h i :=
  if sf : Squarefree n then
    match h with
    | false => (d.A n sf).block d.ν i
    | true => (holList43 d.hol sf i).table
  else empty43 n h i

theorem maass (sf : Squarefree n) (i : ℕ) :
    d.E n false i = (d.A n sf).block d.ν i := by rw [E,dif_pos sf]

theorem holomorphic (sf : Squarefree n) (k : ℕ) :
    d.E n true k = (holList43 d.hol sf k).table := by rw [E,dif_pos sf]

theorem eqn (sf : Squarefree n) (i : ℕ) :
    ∀ j, Eigen37 (1/4+d.ν i) (pull33 ((d.E n false i).b j)) := by
  rw [d.maass sf]
  exact ((d.A n sf).pack i (d.ν i)).valid

theorem approx (sf : Squarefree n) (g : G ∈ finiteLevels38 n h k) {ε : ℝ} (he : 0 < ε) :
    ∃ (t : Finset ℕ) (c : ∀ i, Fin (d.E n h i).d → ℂ),
    (∀ i ∈ t, fits39 h i k) ∧
    (∫ z in region33 n, ‖pull33 G z -
      ∑ i ∈ t, ∑ j, c i j * pull33 ((d.E n h i).b j) z‖^2) < ε := by
  cases h
  · rw [show d.E n false = (d.A n sf).block d.ν from funext (d.maass sf)]
    obtain ⟨t,c,b⟩ := (d.A n sf).approx43 (d.cover n sf) g he
    exact ⟨t,c,by simp [fits39],b⟩
  · obtain ⟨c,b⟩ : ∃ c : Fin (d.E n true k).d → ℂ,
        (∫ z in region33 n, ‖pull33 G z -
          ∑ j, c j * pull33 ((d.E n true k).b j) z‖^2) = 0 := by
      rw [d.holomorphic sf];exact holFull43 d.hol sf g
    let a : ∀ i, Fin (d.E n true i).d → ℂ := fun i =>
      if e : i=k then e.symm ▸ c else 0
    refine ⟨{k},a,by simp [fits39,key39],?_⟩
    simp only [sum_singleton,show a k = c by simp [a],b]
    exact he

def discrete : Discrete39 where
  E := d.E
  ν := d.ν
  distinct := d.inj
  count n sf H := by
    rw [show d.E n false = (d.A n sf).block d.ν from funext (d.maass sf)]
    exact (d.A n sf).count d.gap d.inj H
  bound {n} sf i := by
    rw [d.maass sf]
    exact fun h => (d.A n sf).gap d.gap (((d.A n sf).nonempty i).mp h)
  pde sf i := d.eqn sf i
  dense sf := by
    intro h k G g ε he
    exact d.approx sf g he
end Directory43

end Spec
end Estimate
end MX19
