import Frame39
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

theorem sumPet39 {ι : Type} (sf : Squarefree n) (t : Finset ι)
    (c : ι → ℂ) (A : ι → Field31)
    (a : ∀ i ∈ t, A i ∈ U39 n h k) (g : G ∈ U39 n h k) :
    pet32 (μ33 n) (∑ i ∈ t, c i • A i) G = ∑ i ∈ t, c i * pet32 (μ33 n) (A i) G := by
  have b (i) (hi : i ∈ t) := ((cusp33 regular38).forms.int sf (a i hi) g).const_mul (c i)
  simp only [μ33,Ω33,pet33,← integral_const_mul]
  rw [← integral_finsetSum t b]
  apply integral_congr_ae
  filter_upwards with z
  simp only [dot33,pull33,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc]

namespace Frame39
variable (P : Frame39 n h i)

def coeff (G : Field31) : Vec34 P.d :=
  let b := EuclideanSpace.basisFun (Fin P.d) ℂ
  ∑ a, pet32 (μ33 n) G (P.φ (b a)) • b a

theorem dual (g : G ∈ U39 n h (key39 h i)) (x : Vec34 P.d) :
    pet32 (μ33 n) G (P.φ x) = ⟪x,P.coeff G⟫ := by
  by_cases sf : Squarefree n
  · let b := EuclideanSpace.basisFun (Fin P.d) ℂ
    have w := sumPet39 sf univ (fun j => b.repr x j) (fun j => P.φ (b j))
      (fun _ _ => P.mem _) g
    have r : (∑ j, b.repr x j • P.φ (b j)) = P.φ x := by
      simp_rw [← map_smul,← map_sum,b.sum_repr]
    rw [r] at w
    rw [← swap33,w,star_sum]
    change _ = ⟪x,∑ a, pet32 (μ33 n) G (P.φ (b a)) • b a⟫
    rw [inner_sum]
    apply sum_congr rfl
    intro j _
    rw [star_mul,swap33,b.repr_apply_apply,inner_smul_right]
    change _ * (starRingEnd ℂ) ⟪b j,x⟫ = _
    rw [inner_conj_symm]
  rw [P.empty sf x,map_zero,inner_zero_left,μ33,Ω33,pet33]
  simp [dot33,pull33]

end Frame39

end Spec
end Estimate
end MX19
