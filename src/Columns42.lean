import Ready42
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
variable {N x y c : ℕ} {sg : ℤ} {s : Seeds32} {ν : ℝ} {H₀ : ℝ → ℂ}
open MX18 MX
variable (B : Surface31 N h)

def radial42 (B : Surface31 N h) (i : ℕ) (t : ℝ) :=
  shape31 h (B.k i) (B.ν i) t

def normBK42 (h : Bool) (k : ℕ) (v : ℝ) : ℝ :=
  if h then Real.sqrt (2*π^2 / Real.Gamma k) else Real.sqrt (2*hyper v)

def normDr42 (h : Bool) (n : ℕ) : ℝ :=
  if h then Real.sqrt (4*π) * Real.sqrt n else 2 * Real.sqrt n

/-- Fourier projections of one physical basis. Independent unit phases allow
different choices of representative in the two publications. -/
structure Columns42 (B : Surface31 N h) where
  bk : ℕ → ℕ → ℂ
  dr : ℕ → ℕ → ℂ
  w : ℕ → ℂ
  v : ℕ → ℂ
  uw : ∀ i, ‖w i‖ = 1
  uv : ∀ i, ‖v i‖ = 1
  projectionB : ∀ i, B.live i → ∀ n, 0 < n → ∀ t, 0 < t →
    w i * scaled31 (B.F i) n t =
      bk i n * normBK42 h (B.k i) (B.ν i) * radial42 B i t
  projectionD : ∀ i, B.live i → ∀ n, 0 < n → ∀ t, 0 < t →
    v i * scaled31 (B.F i) n t = dr i n * normDr42 h n * radial42 B i t

theorem normalization42 (u : B.live i) (p : 0 < n) :
    0 < normBK42 h (B.k i) (B.ν i) ∧ 0 < normDr42 h n := by
  have v := (scales (B.modes.in_band (B.modes.cap32 u))).1
  have b : normBK42 h (B.k i) (B.ν i) =
      Real.sqrt (bkBase h (B.modes.k i) (B.modes.ν i)) := by
    unfold normBK42 bkBase;split <;> rfl
  rw [b]
  refine ⟨Real.sqrt_pos.mpr v,?_⟩
  unfold normDr42
  split <;> positivity

theorem asBK42 (i : ℕ) : normBK42 h (B.k i) (B.ν i) =
    Real.sqrt (bkBase h (B.modes.k i) (B.modes.ν i)) := by
  unfold normBK42 bkBase;split <;> rfl

theorem asDr42 (h : Bool) (n : ℕ) :
    (normDr42 h n:ℂ) = (Real.sqrt (drBase h):ℂ) * Real.sqrt n := by
  have hh : Real.sqrt 4 = 2 := by simpa only [show (2:ℝ)^2 = 4 by norm_num] using Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)
  cases h <;> simp [normDr42,drBase,hh]

def canonical42 : Columns42 B where
  bk i n := B.modes.mode i n / normBK42 h (B.k i) (B.ν i)
  dr i n := B.modes.mode i n / normDr42 h n
  w _ := 1
  v _ := 1
  uw _ := norm_one
  uv _ := norm_one
  projectionB i hi n hn t ht := by
    rw [one_mul,(B.physical i hi).positive n hn t ht,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (normalization42 B hi hn).1.ne')]
    rfl
  projectionD i hi n hn t ht := by
    rw [one_mul,(B.physical i hi).positive n hn t ht,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (normalization42 B hi hn).2.ne')]
    rfl

namespace Columns42
variable {B} (a : Columns42 B)
theorem readBK (b : B.live i) (p : 0 < n) :
    a.bk i n = a.w i * B.modes.rho i n := by
  obtain ⟨t,ht,hz⟩ := shape31_some (B.admissible i b)
  have e := a.projectionB i b n p t ht
  rw [(B.physical i b).positive n p t ht,← mul_assoc,radial42] at e
  rw [Modes31.rho,if_pos (show B.modes.live i from b),← asBK42,← mul_div_assoc]
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr (normalization42 B b p).1.ne')).mpr
    (mul_right_cancel₀ hz e.symm)
theorem readDr (b : B.live i) (p : 0 < n) :
    a.dr i n = a.v i * B.modes.dr i n := by
  obtain ⟨t,ht,hz⟩ := shape31_some (B.admissible i b)
  have e := a.projectionD i b n p t ht
  rw [(B.physical i b).positive n p t ht,← mul_assoc,radial42] at e
  rw [Modes31.dr,← asDr42,← mul_div_assoc]
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr (normalization42 B b p).2.ne')).mpr
    (mul_right_cancel₀ hz e.symm)
end Columns42
end Spec
end Estimate
end MX19
