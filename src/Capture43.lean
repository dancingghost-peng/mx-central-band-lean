import Classics43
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

open Module Module.End
namespace Decomp39
variable (D : Decomp39)

/-- Every actual nonzero positive cuspidal Laplace eigenfunction is recovered
pointwise by a unique nonempty block, even for repeated eigenvalues. -/
theorem capture43 (sf : Squarefree n) {l : ℝ} (p : 0 < l)
    (g : G ∈ U39 n false 0) (a : Eigen37 l (pull33 G)) (ne : pull33 G ≠ 0) :
    ∃! i, 1/4 + D.ν i = l ∧ (D.B n false i).d ≠ 0 ∧
      (D.B n false i).view ((D.B n false i).coeff G) = pull33 G := by
  obtain ⟨z,hz⟩ : ∃ z, pull33 G z ≠ 0 := by
    by_contra! b;exact ne (funext b)
  have live := a.live z hz
  have m : Mode39 l (pull33 G) :=
    fun t ht => a.mean live p (reg38.cont _ g.1) ht
  have has : ∃ i, 1/4+D.ν i = l := by
    by_contra! w
    apply ne
    apply D.vanish sf g
    intro i _ x
    rw [← swap33]
    obtain (e|⟨q,h⟩) := D.nativeSignal sf false i x rfl
    · rw [μ33,Ω33,pet33];simp [dot33,e]
    obtain ⟨t,ht,_,u⟩ := separated37 q live (w i)
    rw [radialOrth36 regular38 reg38 sf ((D.B n false i).mem x) g (h t ht) (m t ht) u,
      star_zero]
  obtain ⟨i,rfl⟩ := has
  have s : D.signal false i (pull33 G) := fun _ => Or.inr ⟨live,m⟩
  have v := D.project sf (i:=i) (h:=false) g s
  have d : (D.B n false i).d ≠ 0 := by
    intro b
    rw [empty36 b ((D.B n false i).coeff G),map_zero] at v
    exact ne v.symm
  exact ⟨i,⟨rfl,d,v⟩,fun j e => D.distinct (add_left_cancel e.1)⟩

include D in
theorem allGap43 (sf : Squarefree n) {l : ℝ} (p : 0 < l)
    (g : G ∈ U39 n false 0) (a : Eigen37 l (pull33 G)) (ne : pull33 G ≠ 0) :
    975/4096 ≤ l := by
  obtain ⟨i,⟨e,d,_⟩,_⟩ := D.capture43 sf p g a ne
  linarith [D.bound sf i d]
end Decomp39

theorem Foundations43.allGap (L : Foundations43) (sf : Squarefree n) {l : ℝ} (p : 0 < l)
    (g : G ∈ U39 n false 0) (a : Eigen37 l (pull33 G)) (ne : pull33 G ≠ 0) :
    975/4096 ≤ l := L.spectral.decomp.allGap43 sf p g a ne

end Spec
end Estimate
end MX19
