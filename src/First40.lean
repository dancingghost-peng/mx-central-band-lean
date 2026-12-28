import MaassFirst40
import HolFirst40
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
open scoped NNReal
variable {l t a b x y : ℝ} {u v w : ℝ → ℂ}

namespace Blocks37
variable {V : Resolution34 U39} (A : Blocks37 V)
include A in
theorem firstShape40 (sf : Squarefree n) (h : Bool) (i : ℕ)
    (x : Vec34 (V.block n h i).d) (ht : 0 < t) :
    scaled31 ((V.block n h i).φ x) 1 t =
      extract31 h (V.block n h i).k (V.block n h i).ν ((V.block n h i).φ x) 1 *
        shape31 h (V.block n h i).k (V.block n h i).ν t := by
  by_cases e : (V.block n h i).d = 0
  · rw [empty36 e x,map_zero]
    unfold extract31
    split <;> simp [scaled31,four31]
  have b := V.bounds sf e
  have m := (V.block n h i).mem x
  have p := periodic36 regular38 sf m
  have c := base38 m.1
  suffices ex : ∃ z : ℂ, ∀ s, 0 < s → scaled31 ((V.block n h i).φ x) 1 s =
      z * shape31 h (V.block n h i).k (V.block n h i).ν s by
    obtain ⟨z,r⟩ := ex
    rw [extract31_spec b r]
    exact r t ht
  cases h
  · exact maassFirst40 _ _ b (A.laplace sf i e x) p c.fall
  have w : 2 ≤ (V.block n true i).k ∧ Even (V.block n true i).k := b
  exact holFirst40 _ (c.hol rfl) w.2 p

def first40 (A : Blocks37 V) (sf : Squarefree n) (h : Bool) (i : ℕ) :
    First36 ((V.spectrum regular38).block n h i) where
  first x := extract31 h (V.block n h i).k (V.block n h i).ν ((V.block n h i).φ x.val) 1
  shape x _ ht := A.firstShape40 sf h i x.val ht

end Blocks37

end Spec
end Estimate
end MX19
