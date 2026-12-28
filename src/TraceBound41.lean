import End40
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
variable {T a b r s : ℝ} {z w : ℂ}

def Pair41 (T a : ℝ) : Prop := ∃ z w : ℂ, z+w = a ∧ z*w = 1 ∧ ‖z‖ ≤ T ∧ ‖w‖ ≤ T

theorem rootPair41 (a : ℝ) : ∃ z w : ℂ, z+w = a ∧ z*w = 1 := by
  have ex : ∃ u : ℂ, u^2 = (a:ℂ)^2-4 := by
    by_cases e : 0 ≤ a^2-4
    · exact ⟨↑(Real.sqrt (a^2-4)),by rw [← Complex.ofReal_pow,Real.sq_sqrt e];push_cast;rfl⟩
    refine ⟨Complex.I * Real.sqrt (4-a^2),?_⟩
    rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by linarith)]
    push_cast
    ring
  obtain ⟨u,h⟩ := ex
  exact ⟨(a+u)/2,(a-u)/2,by ring,by linear_combination -h/4⟩

theorem sumCap41 (t : 0 < T) (mul : r*s = 1) (hr : r ≤ T) (hs : s ≤ T) :
    r+s ≤ T+T⁻¹ := by
  apply (mul_le_mul_iff_left₀ t).mp
  rw [add_mul T T⁻¹,inv_mul_cancel₀ t.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)]

theorem Pair41.trace (t : 0 < T) (v : Pair41 T a) : |a| ≤ T+T⁻¹ := by
  obtain ⟨z,w,h,m,u,r⟩ := v
  have b : ‖z‖ * ‖w‖ = 1 := by rw [← norm_mul,m,norm_one]
  rw [← Real.norm_eq_abs,← Complex.norm_real,← h]
  exact (norm_add_le _ _).trans (sumCap41 t b u r)

theorem realLarge41 (h : z+w = (a:ℂ)) (m : z*w = 1) (b : 1 < ‖z‖) :
    z.im = 0 ∧ w.im = 0 := by
  have j : w.im = -z.im := by
    have q := congrArg Complex.im h
    simp only [Complex.add_im,Complex.ofReal_im] at q
    linarith
  by_cases u : z.im = 0
  · exact ⟨u,by simp [j,u]⟩
  have e := congrArg Complex.im m
  rw [Complex.mul_im,Complex.one_im,j] at e
  have r := (mul_eq_zero.mp (show z.im*(w.re-z.re) = 0 by linarith)).resolve_left u
  have c : w = (starRingEnd ℂ) z := Complex.ext (sub_eq_zero.mp r) j
  rw [c,Complex.mul_conj'] at m
  have q : ‖z‖^2 = 1 := by exact_mod_cast m
  nlinarith

theorem singleBound41 (t : 1 ≤ T) (h : z+w = (a:ℂ)) (m : z*w = 1)
    (cap : |a| ≤ T+T⁻¹) : ‖z‖ ≤ T := by
  by_contra! e
  obtain ⟨j,_⟩ := realLarge41 h m (lt_of_le_of_lt t e)
  have hz : (z.re:ℂ) = z := by rw [← Complex.re_add_im z];simp [j]
  have u : z * (a:ℂ) = z^2+1 := by rw [← h,mul_add,m,sq]
  rw [← hz] at u
  have f : z.re*a = z.re^2 + 1 := by exact_mod_cast u
  have q : ‖z‖*|a| = ‖z‖^2+1 := by
    rw [← hz,Complex.norm_real,Real.norm_eq_abs,← abs_mul,f,sq_abs,abs_of_pos (by positivity)]
  have pt : 0 < T := by linarith
  have k := mul_le_mul_of_nonneg_left cap (norm_nonneg z)
  rw [q] at k
  have d := mul_le_mul_of_nonneg_left k pt.le
  rw [← mul_assoc,mul_comm T ‖z‖,mul_assoc,mul_add T T,mul_inv_cancel₀ pt.ne'] at d
  have l : 1 < T*‖z‖ := lt_of_lt_of_le (t.trans_lt e) (le_mul_of_one_le_left (norm_nonneg _) t)
  nlinarith [mul_pos (sub_pos.mpr e) (sub_pos.mpr l)]

theorem pairIff41 (t : 1 ≤ T) : Pair41 T a ↔ |a| ≤ T+T⁻¹ := by
  refine ⟨Pair41.trace (by linarith),fun k => ?_⟩
  obtain ⟨z,w,h,m⟩ := rootPair41 a
  exact ⟨z,w,h,m,singleBound41 t h m k,
    singleBound41 t ((add_comm _ _).trans h) ((mul_comm _ _).trans m) k⟩

end Spec
end Estimate
end MX19
