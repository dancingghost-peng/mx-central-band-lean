import Equation46
import Assemble46
import Local45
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
open DirichletCharacter
open scoped Real
variable {q m N b : ℕ} {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
variable [Fact q.Prime] {χ : Char45 q} {D : Bad46} {G : ℂ → ℂ}
   {δ : Fin m → ℂ} {ψ : AddChar (ZMod q) ℂ}

theorem Equation46.openProduct (E : Equation46 a D G δ ψ χ)
    (u : absolute44 a) (hn : 0 < N) (s : ℂ) (hs : s.re < 0) :
    E.L s * mon46 N s =
      G s * (∏ j, δ j) * ∑' r,
        spec45 a m D.expand ψ χ r * mon46 (ratio45 D.expand m q N r) (-s) := by
  rw [E.fe s hs,D.evaluate χ hs,ramified46]
  have d := dualAbs46 u χ hs
  have v := localAbs46 D.fixed D.pos χ hs
  simp_rw [← atomMatch46 a D χ ψ m hn s,tsum_mul_left]
  rw [← tsum_mul_tsum_of_summable_norm d v]
  unfold dual46 series46 localSum46
  ring

theorem Equation46.leftEdge (E : Equation46 a D G δ ψ χ) (W : Window46 w)
    (r : archReg46 G) (u : absolute44 a) (hn : 0 < N) (t : ℝ) :
    MX18.row (edge46 w E.L N 2) (-3) t =
      ∑' j, spec45 a m D.expand ψ χ j *
      ((arch46 W r).rotate (∏ i, δ i)).atom (ratio45 D.expand m q N j) t := by
  let s := absc46 (-1) t
  have hs : s.re < 0 := by unfold s;rw [realLine46];norm_num
  have z : absc46 2 (t+↑(-3:ℝ)*Complex.I) = s := by
    unfold s absc46
    push_cast
    linear_combination 3*Complex.I_sq
  rw [MX18.row,edge46,z,mul_assoc,mul_assoc,E.openProduct u hn s hs]
  simp only [← tsum_mul_left]
  apply tsum_congr
  intro j
  have f : -s = 1+t*Complex.I := by simp [s,absc46,sub_eq_add_neg,add_comm]
  change _ = spec45 a m D.expand ψ χ j *
    ((ratio45 D.expand m q N j:ℂ) * (((∏ i, δ i) * archH46 w G 1 t) *
      wave45 (ratio45 D.expand m q N j) t))
  have l : mon46 (ratio45 D.expand m q N j) (-s) =
      (ratio45 D.expand m q N j:ℂ)*wave45 (ratio45 D.expand m q N j) t ∨
      spec45 a m D.expand ψ χ j = 0 := by
    by_cases e : j.1 = 0
    · right; simp [spec45,term45,e]
    left
    have hq := (Fact.out : q.Prime).pos
    have a1 := D.pos j.2
    have v : 0 < ratio45 D.expand m q N j := by unfold ratio45; positivity
    rw [f,monWave46,Real.exp_log v]
  change _ = _ * (_ * (((∏ i, δ i) * (norm46 * (mellin (g46 w) s * G s))) * _))
  rcases l with l|l
  · rw [l];ring
  simp [l]

end Spec
end Estimate
end MX19
