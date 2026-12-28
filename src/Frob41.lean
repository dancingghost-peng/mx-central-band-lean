import Ratio41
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
structure Cohom41 (n k p : ℕ) where
  d : ℕ
  U : Module.End ℂ (Fin d → ℂ)
  pureWeight : ∀ (y : Fin d → ℂ) (c : ℂ), y ≠ 0 → U y = c • y → ‖c‖ = scale41 k p
  realization : ∀ {ν : ℝ} {F : Field31} {L : ℕ → ℝ}, Source41 n true k ν F L →
    ∃ v : Fin d → ℂ, v ≠ 0 ∧ U (U v) + ((p:ℂ)^(k-1)) • v =
      (arith41 F k p / arith41 F k 1) • U v

theorem scaleSq41 (hk : 2 ≤ k) (hp : p.Prime) :
    (scale41 k p:ℂ)^2 = (p:ℂ)^(k-1) := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have e : scale41 k p ^ 2 = (p:ℝ)^(k-1) := by
    rw [scale41,← Real.rpow_mul_natCast pos.le,
      show ((k:ℝ)-1)/2 * ↑(2:ℕ) = ↑(k-1:ℕ) by rw [Nat.cast_sub (by omega : 1 ≤ k)];push_cast;ring,
      Real.rpow_natCast]
  exact_mod_cast e

theorem frobPair41 (C : Cohom41 n k p) (hp : p.Prime) {ν : ℝ} {L : ℕ → ℝ}
    (s : Source41 n true k ν F L) : Pair41 1 (L p) := by
  obtain ⟨z,w,h,m⟩ := rootPair41 (L p)
  obtain ⟨v,ne,eq⟩ := C.realization s
  have b : 2 ≤ k ∧ Even k := s.valid
  rw [(s.arith hp).2,Complex.ofReal_mul,← h,← scaleSq41 b.1 hp] at eq
  let A : ℂ := scale41 k p
  have t : 0 < scale41 k p := by have := hp.pos;unfold scale41;positivity
  have one (r : ℂ) (y : Fin C.d → ℂ) (hy : y ≠ 0) (e : C.U y = (A*r) • y) :
      ‖r‖ = 1 := by
    have l := C.pureWeight _ _ hy e
    rw [norm_mul,show ‖A‖ = scale41 k p by unfold A; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos t]] at l
    exact mul_left_cancel₀ t.ne' (l.trans (mul_one _).symm)
  have r : ‖z‖ * ‖w‖ = 1 := by rw [← norm_mul,m,norm_one]
  refine ⟨z,w,h,m,?_⟩
  let y := C.U v - (A*w) • v
  by_cases dead : y = 0
  · have u := one w v ne (sub_eq_zero.mp dead)
    rw [u,mul_one] at r
    exact ⟨r.le,u.le⟩
  have e : C.U y = (A*z) • y := by
    unfold y
    rw [map_sub,map_smul,smul_sub,smul_smul,show A*z*(A*w) = A^2 by rw [mul_mul_mul_comm,m,mul_one,sq]]
    change C.U (C.U v) + A^2 • v = (A*(z+w)) • C.U v at eq
    rw [mul_add,add_smul] at eq
    rw [sub_eq_sub_iff_add_eq_add]
    exact eq
  have u := one z y dead e
  rw [u,one_mul] at r
  exact ⟨u.le,r.le⟩
end Spec
end Estimate
end MX19
