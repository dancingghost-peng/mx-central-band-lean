import Signal39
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

def ps (n : ℕ) (h : Bool) (G : Field31) := fun j => (D.B n h j).coeff G

theorem partialPair (sf : Squarefree n) {t : Finset ℕ} (w : ∀ j ∈ t, fits39 h j k)
    (g : G ∈ U39 n h k) (hi : i ∈ t) (x : Vec34 (D.B n h i).d) :
    pet32 (μ33 n) (D.total n h t (D.ps n h G)) ((D.B n h i).φ x) =
    pet32 (μ33 n) G ((D.B n h i).φ x) := by
  rw [D.pairTotal sf w _ ((D.B n h i).fit (w i hi) _),sum_eq_single_of_mem i hi]
  · have m : G ∈ U39 n h (key39 h i) := by
      cases h
      · rw [maass39 n _ k];exact g
      · rw [w i hi rfl];exact g
    exact ((D.B n h i).iso _ _).trans ((D.B n h i).dual m x).symm
  exact fun j hj ne => D.orth sf (w j hj) (w i hi) ne _ _

theorem against (sf : Squarefree n) {t : Finset ℕ} (w : ∀ j ∈ t, fits39 h j k)
    (g : G ∈ U39 n h k) (x : ∀ j, Vec34 (D.B n h j).d) :
    pet32 (μ33 n) (D.total n h t x) (G-D.total n h t (D.ps n h G)) = 0 := by
  have y := D.memTotal w (D.ps n h G)
  rw [D.pairTotal sf w _ (submem34 g y)]
  apply sum_eq_zero
  intro j hj
  rw [← swap33,subpair34 regular38 sf g y ((D.B n h j).fit (w _ hj) _),
    D.partialPair sf w g hj,sub_self,star_zero]

theorem best (sf : Squarefree n) {t : Finset ℕ} (w : ∀ j ∈ t, fits39 h j k)
    (g : G ∈ U39 n h k) (x : ∀ j, Vec34 (D.B n h j).d) :
    (∫ z in region33 n, ‖pull33 G z - pull33 (D.total n h t (D.ps n h G)) z‖^2) ≤
    ∫ z in region33 n, ‖pull33 G z - pull33 (D.total n h t x) z‖^2 := by
  let P := D.total n h t (D.ps n h G)
  let Y := D.total n h t x
  have p := D.memTotal w (D.ps n h G)
  have y := D.memTotal w x
  have v := submem34 g p
  have e : pet32 (μ33 n) (Y-P) (G-P) = 0 := by
    rw [subpair34 regular38 sf y p v]
    exact sub_eq_zero.mpr ((D.against sf w g x).trans (D.against sf w g _).symm)
  have b := zeroapprox33 (cusp33 regular38).forms sf (submem34 y p) v e
  change ‖pet32 (μ33 n) (G-P) (G-P)‖ ≤
      ∫ z in region33 n, ‖pull33 (G-P) z - pull33 (Y-P) z‖^2 at b
  have eq (z : ℍ) : pull33 (G-P) z - pull33 (Y-P) z = pull33 G z - pull33 Y z :=
    sub_sub_sub_cancel_right _ _ _
  simp_rw [eq] at b
  have j (z : ℍ) : dot33 (G-P) (G-P) z = ((‖pull33 G z - pull33 P z‖^2:ℝ):ℂ) := by
    change pull33 (G-P) z * star (pull33 (G-P) z) = ((‖pull33 (G-P) z‖^2:ℝ):ℂ)
    simp [Complex.mul_conj,Complex.sq_norm]
  rw [μ33,Ω33,pet33] at b
  simp_rw [j] at b
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at b
  exact b

theorem resolve (sf : Squarefree n) (g : G ∈ U39 n h k) {ε : ℝ} (he : 0 < ε) :
    ∃ t : Finset ℕ, (∀ i ∈ t, fits39 h i k) ∧
      (∫ z in region33 n, ‖pull33 G z -
        ∑ i ∈ t, pull33 ((D.B n h i).φ ((D.B n h i).coeff G)) z‖^2) < ε := by
  obtain ⟨t,x,w,b⟩ := D.approx sf g he
  exact ⟨t,w,by simpa only [D.pullTotal,ps] using (D.best sf w g x).trans_lt b⟩

end Decomp39

end Spec
end Estimate
end MX19
