import Synthesis
open MeasureTheory Real FourierTransform
open scoped FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- K is the Bessel transform in log coordinates. The only analytic
input is its 1-dimensional Mellin transform on two vertical lines. -/
structure BK (K : ℝ → ℂ) (C : ℝ) where
  one : ℝ → ℂ
  neg : ℝ → ℂ
  main : Vertical K one (-(1/2)) 0 C
  left : Vertical K neg (7/2) 8 C
  pos : 0 ≤ C

def testCost (p q : Test) (C : ℝ) :=
  let f := p.scale (7/2)
  let g := q.scale (7/2)
  max 0 (max (C*((p.scale (-(1/2))).mass + (q.scale (-(1/2))).mass))
    (max (C*(f.mass + g.mass)) (max (C*(f.cost 8 + g.mass)) (C*(g.cost 8 + f.mass)))))

theorem cost_pos (p q : Test) (C : ℝ) : 0 ≤ testCost p q C := le_max_left _ _

def coeffI (K : ℝ → ℂ) (p q : Test) (x s t : ℝ) :=
  integral2 K p q (2*Real.log x) s t

variable {K : ℝ → ℂ} {C x : ℝ}

theorem BK.main_bound (h : BK K C) (p q : Test) (hx : 0 < x) (s t : ℝ) :
    x * ‖coeffI K p q x s t‖ ≤ testCost p q C := by
  have a := line_left (p.scale (-(1/2))) (q.scale (-(1/2)))
    (translate_bound h.main (2*Real.log x)) s t
  rw [pow_zero,one_mul] at a
  rw [coeffI,h.main.separate,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),show -(1/2:ℝ)*(2*Real.log x) = -Real.log x by ring,
    Real.exp_neg,Real.exp_log hx,← mul_assoc,mul_inv_cancel₀ hx.ne',one_mul]
  exact a.trans ((le_max_left _ _).trans (le_max_right _ _))

theorem BK.weighted (h : BK K C) (p q : Test) (hx : 0 < x) (s t : ℝ) :
    (max (max 1 x) (max |s| |t|))^8 * ‖coeffI K p q x s t‖ ≤ testCost p q C * x^7 := by
  let z := 2*Real.log x
  let f := p.scale (7/2)
  let g := q.scale (7/2)
  let m := translate h.neg z
  let A := testCost p q C
  have hb : SymbolBound m 8 C := translate_bound h.left z
  have hc : SymbolBound m 0 C := by
    intro w
    rw [pow_zero,mul_one]
    exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀
      (by simp : (1:ℝ) ≤ 1+|w|) (n:=8))).trans (hb w)
  have hi : ‖coeffI K p q x s t‖ = x^7 * ‖pair m f g s t‖ := by
    rw [coeffI,h.left.separate,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),show (7/2:ℝ)*(2*Real.log x) = (7:ℕ)*Real.log x by push_cast; ring,
      Real.exp_nat_mul,Real.exp_log hx]
  have ht : max |s| |t| ^ 8 * ‖pair m f g s t‖ ≤ A := by
    rcases le_total |s| |t| with e|e
    · rw [max_eq_right e,pair_comm]
      apply (line_left g f hb t s).trans
      unfold A testCost
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    · rw [max_eq_left e]
      apply (line_left f g hb s t).trans
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hu : ‖pair m f g s t‖ ≤ A := by
    have l := line_left f g hc s t
    rw [pow_zero,one_mul] at l
    exact l.trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  rcases le_total (max 1 x) (max |s| |t|) with e|e
  · rw [max_eq_right e,hi,mul_left_comm,mul_comm (testCost _ _ _)]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  · rw [max_eq_left e]
    rcases le_total 1 x with i|i
    · rw [max_eq_right i,show x^8 = x*x^7 by ring,mul_right_comm]
      exact mul_le_mul_of_nonneg_right (h.main_bound p q hx s t) (by positivity)
    · rw [max_eq_left i,one_pow,one_mul,hi,mul_comm (x^7)]
      exact mul_le_mul_of_nonneg_right hu (by positivity)

end MX18
