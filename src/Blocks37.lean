import End36
import Sigma37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


open scoped ComplexInnerProductSpace
variable {l : ℝ} {f : ℍ → ℂ} {R : Ambient33} {n i j : ℕ}

theorem Eigen37.live (v : Eigen37 l f) (z : ℍ) (e : f z ≠ 0) : Live37 l := by
  by_cases r : (f z).re = 0
  · refine ⟨_,v.2,z,?_⟩
    rw [coord37val]
    exact fun h => e (Complex.ext r h)
  exact ⟨_,v.1,z,by rw [coord37val];exact r⟩

theorem Eigen37.mean (v : Eigen37 l f) (u : Live37 l) (hl : 0 < l) (c : Continuous f)
    {t : ℝ} (ht : 0 < t) (z : ℍ) :
    radial36 t f z = sigma37 l t * f z := by
  have b : IntegrableOn f (Metric.ball z t) :=
    (c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have a := v.1.mean u hl ht z
  have d := v.2.mean u hl ht z
  simp_rw [coord37val] at a d
  apply Complex.ext
  · rw [radial36,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact (integral_re b).symm.trans a
  rw [radial36,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact (integral_im b).symm.trans d

theorem nonzero37 {U : CuspSpace32} (B : Band34 U n false) (v : B.d ≠ 0) :
    ∃ x z, pull33 (B.φ x) z ≠ 0 := by
  let i : Fin B.d := ⟨0,Nat.pos_of_ne_zero v⟩
  let x : Vec34 B.d := WithLp.toLp 2 (fun _ : Fin B.d => (1:ℂ))
  have nx : x ≠ 0 := fun e => one_ne_zero (congrArg (fun y : Vec34 B.d => y i) e)
  refine ⟨x,?_⟩
  by_contra h
  push Not at h
  have q : ⟪x,x⟫ = 0 := by
    rw [← B.iso,μ33,Ω33,pet33]
    simp [dot33,h]
  exact nx (inner_self_eq_zero.mp q)

def eigenvalue37 {U : CuspSpace32} (B : Band34 U n false) := 1/4 + B.ν
structure Blocks37 (V : Resolution34 (atLevel33 R)) : Prop where
  labels : ∀ {n}, Squarefree n → ∀ (h : Bool) {i j},
    (V.block n h i).d ≠ 0 → (V.block n h j).d ≠ 0 →
    (if h then (V.block n h i).k = (V.block n h j).k
     else (V.block n h i).ν = (V.block n h j).ν) → i = j
  laplace : ∀ {n}, Squarefree n → ∀ i, (V.block n false i).d ≠ 0 →
    ∀ x, Eigen37 (eigenvalue37 (V.block n false i)) (pull33 ((V.block n false i).φ x))

namespace Blocks37
variable {V : Resolution34 (atLevel33 R)} (A : Blocks37 V)

theorem pos (V : Resolution34 (atLevel33 R)) (sf : Squarefree n)
    (h : (V.block n false i).d ≠ 0) : 0 < eigenvalue37 (V.block n false i) := by
  have t : -(7/64:ℝ)^2 ≤ (V.block n false i).ν := V.bounds sf h
  unfold eigenvalue37
  linarith

include A in
theorem live (sf : Squarefree n) (h : (V.block n false i).d ≠ 0) :
    Live37 (eigenvalue37 (V.block n false i)) := by
  obtain ⟨x,z,e⟩ := nonzero37 _ h
  exact (A.laplace sf i h x).live z e

def modes (c : Reg36 R) : Modes36 V where
  hol sf _ _ hi hj e := A.labels sf true hi hj e
  σ n i := sigma37 (eigenvalue37 (V.block n false i))
  mean := by
    intro n sf i x t ht _ z
    by_cases b : (V.block n false i).d = 0
    · rw [empty36 b x,map_zero,show pull33 0 = 0 from rfl]
      simp [radial36]
    exact (A.laplace sf i b x).mean (A.live sf b) (pos V sf b)
      (c.cont _ ((V.block n false i).mem x).1) ht z
  sep sf _ _ hi hj ne := separated37 (A.live sf hi) (A.live sf hj) (by
    intro e
    apply ne
    exact A.labels sf false hi hj (add_left_cancel e))
end Blocks37

end Spec
end Estimate
end MX19
