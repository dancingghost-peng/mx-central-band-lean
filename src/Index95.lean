import Cusp95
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

variable {h : Bool} {G : Field31} {k : ℕ}
open Module Module.End
theorem finite_window (A : Energy43 sf) (H : ℝ) :
    {ν : ℝ | A.W ν ≠ ⊥ ∧ ν ≤ H^2}.Finite := by
  have p : 0 < 5/4+H^2 := by positivity
  have s := compactCut43 A.compact (symmetric43 A.j) (inv_pos.mpr p)
  refine (s.preimage poleInj43.injOn).subset ?_
  rintro ν ⟨h,b⟩
  refine ⟨hasEigenvalue_iff.mpr h,?_⟩
  obtain ⟨x,m,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨_,_,_,_,v⟩ := A.regular m ne
  have q : 0 < 5/4+ν := by linarith
  rw [pole43,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q]
  exact (inv_le_inv₀ p q).mpr (by linarith)


theorem enumerate (A : AllEnergy43) :
    ∃ ν : ℕ → ℝ, Function.Injective ν ∧
      ∀ n, ∀ sf : Squarefree n, ∀ u, (A n sf).W u ≠ ⊥ → u ∈ Set.range ν := by
  have c (n) (sf : Squarefree n) : (present43 A n sf).Countable := by
    have h := Set.countable_iUnion (fun j : ℕ => (finite_window (A n sf) (j:ℝ)).countable)
    apply h.mono
    intro u p
    obtain ⟨j,hj⟩ := exists_nat_gt (|u|+1)
    exact mem_iUnion.mpr ⟨j,p,by nlinarith [le_abs_self u,abs_nonneg u]⟩
  obtain ⟨ν,d,r⟩ := number43 (Set.countable_iUnion fun n =>
    Set.countable_iUnion fun sf : Squarefree n => c n sf)
  exact ⟨ν,d,fun n sf u h => r (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨sf,h⟩⟩)⟩

structure Index95 where
  A : AllEnergy43
  hol : Valence43
  ν : ℕ → ℝ
  inj : Function.Injective ν
  cover : ∀ n, ∀ sf : Squarefree n, ∀ u, (A n sf).W u ≠ ⊥ → u ∈ Set.range ν

def numbered (A : AllEnergy43) (v : Valence43) : Index95 :=
  ⟨A,v,(enumerate A).choose,(enumerate A).choose_spec.1,
    (enumerate A).choose_spec.2⟩

namespace Index95
variable (d : Index95)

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
    simp only [Finset.sum_singleton,show a k = c by simp [a],b]
    exact he

def discrete {s : Seeds32} (t : Ready42 s) : Discrete39 where
  E := d.E
  ν := d.ν
  distinct := d.inj
  count n sf H := by
    rw [show d.E n false = (d.A n sf).block d.ν from funext (d.maass sf)]
    refine ((finite_window (d.A n sf) H).preimage d.inj.injOn).subset ?_
    exact fun i h => ⟨((d.A n sf).nonempty i).mp h.1,h.2⟩
  bound {n} sf i := by
    rw [d.maass sf]
    intro h
    obtain ⟨x,m,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (((d.A n sf).nonempty i).mp h)
    obtain ⟨g,_,v,j,p⟩ := (d.A n sf).regular m ne
    linarith [from_regular t sf v j p]
  pde sf i := d.eqn sf i
  dense sf := by
    intro h k G g ε he
    exact d.approx sf g he
end Index95


def energies : AllEnergy43 := fun _ sf =>
  let d := MX94.make sf
  (AtLevel43.mk d.domain (MX90.stable d.green) d.ends d.boxes d.rapid).energy

def build {s : Seeds32} (t : Ready42 s) : Discrete39 :=
  (numbered energies (v43 sturm)).discrete t
end MX95
