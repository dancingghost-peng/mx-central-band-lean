import Frame96
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX96
open ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 44000
variable {n N i x y : ℕ} {sf : Squarefree n} {l : ℝ} {f : ℍ → ℂ} {s : Seeds32} {h : Bool} {sg : ℤ}
attribute [local irreducible] code32 origin32 key32
open MX90

open Finset
variable {C U L α : ℝ}

def dot (a : Family N) (h : Bool) (L : ℝ) (i : ℕ) (b : ℕ → ℂ) :=
  ∑ n ∈ window31 L, b n * (Real.sqrt n:ℂ) * a.dr h i n
def quad (a : Family N) (h : Bool) (U L : ℝ) (b : ℕ → ℂ) :=
  ∑ i ∈ a.cut h U, drWeight h (a.k h i) (a.ν h i) * ‖dot a h L i b‖^2

/-- The real-coefficient restriction of Drappeau 4.7, q0=1, cusp infinity.
The constant is fixed before both the level and physical basis. -/
def DrReal := ∀ α : ℝ, 0 < α → ∃ C : ℝ, ∀ N, Squarefree N →
  ∀ a : Family N, a.Valid → ∀ h U L, 1 ≤ U → 1/2 ≤ L → ∀ b : ℕ → ℝ,
    quad a h U L (fun n => b n) ≤
      C * (U^2+L^(1+α)/(N:ℝ)) * ∑ n ∈ window31 L, (b n)^2

theorem split_dot (a : Family N) (h : Bool) (L : ℝ) (i : ℕ) (b : ℕ → ℂ) :
    ‖dot a h L i b‖^2 ≤ 2*(‖dot a h L i (fun n => (b n).re)‖^2
      + ‖dot a h L i (fun n => (b n).im)‖^2) := by
  let R := dot a h L i (fun n => (b n).re)
  let P := dot a h L i (fun n => (b n).im)
  have e : dot a h L i b = R + P*Complex.I := by
    unfold R P dot
    rw [sum_mul,←sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    conv_lhs => rw [← Complex.re_add_im (b n)]
    ring
  rw [e]
  have g := norm_add_le R (P*Complex.I)
  rw [norm_mul,Complex.norm_I,mul_one] at g
  exact (pow_le_pow_left₀ (norm_nonneg _) g 2).trans
    (by change _ ≤ 2*(‖R‖^2+‖P‖^2);nlinarith [sq_nonneg (‖R‖-‖P‖)])

theorem dr (r : DrReal) (d : Ready42 s) (ha : 0 < α) :
    ∃ C : ℝ, ∀ N, Squarefree N → ∀ h, Dr42 (fixedCols42 s N h) C α := by
  obtain ⟨C,c⟩ := r α ha
  refine ⟨2*C, fun N sf h U L hu hl I J hi hj b => ?_⟩
  have hn : 0 < N := Nat.pos_of_ne_zero sf.ne_zero
  have ei : I = rows s N h U :=
    Finset.ext fun i => (hi i).trans (Columns42.height (B:=Tab s N h) hu i).symm
  have ej : J = window31 L := Finset.ext fun n => (hj n).trans (window31_mem hl).symm
  rw [ei,ej,Nat.div_self hn,(Nat.coprime_one_right N).gcd_eq_one,Nat.cast_one,
      Real.sqrt_one,one_mul,one_div,inv_mul_eq_div]
  let a := physical s N
  let br := fun n => (b n).re
  let bi := fun n => (b n).im
  have w := c N sf a (certify d sf) h U L hu hl
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add (w br) (w bi))
    (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq ?_))
  · change quad a h U L b ≤ _
    unfold quad
    rw [←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i m
    have r₀ : (Tab s N h).live i := live (s:=s) (N:=N) (h:=h) (U:=U) m
    have p₀ := (scales ((Tab s N h).modes.in_band ((Tab s N h).modes.cap32 r₀))).2.1.le
    have p : 0 ≤ drWeight h (a.k h i) (a.ν h i) := p₀
    rw [← mul_add, mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (split_dot a h L i b) p
  · have e : ∑ n ∈ window31 L, ‖b n‖^2 =
        (∑ n ∈ window31 L, (br n)^2) + ∑ n ∈ window31 L, (bi n)^2 := by
      rw [←sum_add_distrib]
      exact sum_congr rfl fun n _ => by
        rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply];simp only [br,bi,sq]
    rw [e];ring
end MX96
