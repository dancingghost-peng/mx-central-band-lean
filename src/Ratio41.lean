import Source41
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
variable {ν : ℝ} {L : ℕ → ℝ}

def ratio41 (F : Field31) (p : ℕ) (t : ℝ) :=
  (scaled31 F p t / scaled31 F 1 t).re

theorem Source41.atPrime (u : Source41 n h k ν F L) (hp : p.Prime)
    {t : ℝ} (ht : 0 < t) :
    scaled31 F p t = (L p:ℂ) * scaled31 F 1 t := by
  have e := u.recLaw t ht p hp 1 one_pos
  simpa [hp.not_dvd_one] using e.symm

theorem Source41.ratio (u : Source41 n h k ν F L) (hp : p.Prime)
    {t : ℝ} (ht : 0 < t) (nz : scaled31 F 1 t ≠ 0) :
    ratio41 F p t = L p := by
  rw [ratio41,u.atPrime hp ht,mul_div_cancel_right₀ _ nz,Complex.ofReal_re]

theorem Source41.sample (u : Source41 n h k ν F L) :
    ∃ t : ℝ, 0 < t ∧ scaled31 F 1 t ≠ 0 := by
  obtain ⟨t,b,c⟩ := shape31_some u.valid
  obtain ⟨z,w,d⟩ := u.first
  exact ⟨t,b,by rw [d t b]; exact mul_ne_zero w c⟩

def scale41 (k p : ℕ) := (p:ℝ)^(((k:ℝ)-1)/2)

def arith41 (F : Field31) (k m : ℕ) :=
  (Real.exp (2*π):ℂ)*(m:ℂ)^(k/2)*four31 (fun x => F x (1/m)) m

theorem arithScaled41 (F : Field31) (ev : Even k) (hm : 0 < m) :
    arith41 F k m = (Real.exp (2*π):ℂ)*scale41 k m*scaled31 F m 1 := by
  have pos : 0 < (m:ℝ) := by positivity
  have eq : scale41 k m * Real.sqrt m = (m:ℝ)^(k/2) := by
    rw [scale41,Real.sqrt_eq_rpow,← Real.rpow_add pos]
    have d : 2*(k/2) = k := Nat.mul_div_cancel' (even_iff_two_dvd.mp ev)
    have f : (2:ℝ)*↑(k/2:ℕ) = k := by exact_mod_cast d
    rw [show ((k:ℝ)-1)/2+1/2 = ↑(k/2:ℕ) by linarith,Real.rpow_natCast]
  rw [arith41,scaled31,← mul_assoc, mul_assoc _ (↑(scale41 k m):ℂ),← Complex.ofReal_mul (scale41 k m),eq]
  push_cast
  rfl

theorem Source41.arith (u : Source41 n true k ν F L) (hp : p.Prime) :
    arith41 F k 1 ≠ 0 ∧
    arith41 F k p / arith41 F k 1 = ((scale41 k p * L p:ℝ):ℂ) := by
  have a : 2 ≤ k ∧ Even k := u.valid
  have nz : scaled31 F 1 1 ≠ 0 := by
    obtain ⟨c,r,e⟩ := u.first
    rw [e 1 one_pos,shape31,if_pos rfl]
    exact mul_ne_zero r (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [arithScaled41 F a.2 one_pos, arithScaled41 F a.2 hp.pos,u.atPrime hp one_pos,
    show scale41 k 1 = 1 by simp [scale41],Complex.ofReal_one,mul_one]
  have v := mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos (2*π)).ne') nz
  refine ⟨v,(div_eq_iff v).mpr ?_⟩
  push_cast
  ring
end Spec
end Estimate
end MX19
