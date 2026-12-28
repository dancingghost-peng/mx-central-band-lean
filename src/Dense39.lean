import Coeff39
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

namespace Decomp39
variable (D : Decomp39)

def total (n : ℕ) (h : Bool) (t : Finset ℕ) (x : ∀ i, Vec34 (D.B n h i).d) :=
  ∑ i ∈ t, (D.B n h i).φ (x i)

theorem pullTotal (t : Finset ℕ) (x : ∀ i, Vec34 (D.B n h i).d) (z : ℍ) :
    pull33 (D.total n h t x) z = ∑ i ∈ t, pull33 ((D.B n h i).φ (x i)) z := by
  simp only [total,pull33,Finset.sum_apply]

theorem memTotal {t : Finset ℕ} (w : ∀ j ∈ t, fits39 h j k)
    (x : ∀ i, Vec34 (D.B n h i).d) : D.total n h t x ∈ U39 n h k := by
  have e := (cusp33 regular38).forms.linear n h k t (fun _ => 1)
    (fun i => (D.B n h i).φ (x i)) (fun i hi => (D.B n h i).fit (w i hi) _)
  convert e using 1
  funext a b
  simp only [total,Finset.sum_apply,one_mul]

theorem pairTotal (sf : Squarefree n) {t : Finset ℕ} (w : ∀ j ∈ t, fits39 h j k)
    (x : ∀ i, Vec34 (D.B n h i).d) (g : G ∈ U39 n h k) :
    pet32 (μ33 n) (D.total n h t x) G =
      ∑ i ∈ t, pet32 (μ33 n) ((D.B n h i).φ (x i)) G := by
  simpa only [one_smul,one_mul,total] using sumPet39 sf t (fun _ => 1)
    (fun i => (D.B n h i).φ (x i)) (fun i hi => (D.B n h i).fit (w i hi) _) g

theorem approx (sf : Squarefree n) (g : G ∈ U39 n h k) {ε : ℝ} (he : 0 < ε) :
    ∃ (t : Finset ℕ) (x : ∀ i, Vec34 (D.B n h i).d), (∀ i ∈ t, fits39 h i k) ∧
      (∫ z in region33 n, ‖pull33 G z - pull33 (D.total n h t x) z‖^2) < ε := by
  have u : G ∈ finiteLevels38 n h k := by rw [finiteEq38,levelsEq38];exact g
  simpa only [D.pullTotal] using D.dense sf u ε he

theorem vanish (sf : Squarefree n) (g : G ∈ U39 n h k)
    (zero : ∀ j, fits39 h j k → ∀ y, pet32 (μ33 n) G ((D.B n h j).φ y) = 0) :
    pull33 G = 0 := by
  apply vanish36 (cusp33 regular38).forms sf g (reg38.cont _ g.1)
  by_contra ne
  obtain ⟨t,x,w,lt⟩ := D.approx sf g (norm_pos_iff.mpr ne)
  apply (not_le.mpr lt)
  apply zeroapprox33 (cusp33 regular38).forms sf (D.memTotal w x) g
  rw [D.pairTotal sf w x g]
  exact sum_eq_zero (fun j hj => by rw [← swap33,zero _ (w j hj),star_zero])
end Decomp39

end Spec
end Estimate
end MX19
