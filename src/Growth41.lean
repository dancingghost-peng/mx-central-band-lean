import TraceBound41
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
theorem growth41 {A B C : ℝ} (b : 0 ≤ B)
    (d : ∀ᶠ n : ℕ in atTop, A^n ≤ C * n * B^n) : A ≤ B := by
  by_contra! u
  have a := b.trans_lt u
  have v := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (div_nonneg b a.le)
    ((div_lt_one a).mpr u)).const_mul C
  rw [mul_zero] at v
  obtain ⟨n,e,h⟩ := (d.and (v.eventually (gt_mem_nhds one_pos))).exists
  simp only [pow_one,div_pow,← mul_div_assoc] at h
  exact (not_lt_of_ge e) (by simpa [mul_assoc] using (div_lt_one (pow_pos a n)).mp h)

theorem optimize41 {x P : ℝ} (hp : 1 < P)
    (g : ∀ T : ℝ, P^8 < T → ∃ C : ℝ, ∀ᶠ d : ℕ in atTop,
      (|x|^64*P)^d ≤ C*d*T^d) :
    |x| ≤ P^((7:ℝ)/64) := by
  have pos : 0 < P := by linarith
  by_contra! u
  have v := pow_lt_pow_left₀ u (by positivity) (by decide : (64:ℕ) ≠ 0)
  rw [← Real.rpow_mul_natCast pos.le] at v
  norm_num at v
  have t : P^8 < |x|^64*P := by rw [show P^8 = P^7*P by ring];gcongr
  obtain ⟨T,ht,lt⟩ := exists_between t
  obtain ⟨_,k⟩ := g T ht
  exact lt.not_ge (growth41 (by exact le_trans (by positivity) ht.le) k)
end Spec
end Estimate
end MX19
