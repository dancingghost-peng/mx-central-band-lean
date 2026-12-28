import Front32
import Compact32
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open scoped Topology
variable {N x y : ℕ} {sg : ℤ} {χ : ℝ → ℂ}
namespace Sources31
variable (a : Sources31)

theorem inverse_abs32 (sf : Squarefree N) (hs : sg=1 ∨ sg= -1)
    (p : Test) (hc : ∀ u, χ (Real.exp u) = p.f u)
    (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    Summable fun u : a.Roster N sg => ‖a.whole χ t x y u‖ := by
  obtain ⟨A,hA,e,_⟩ := transform32 p hc hs t
  obtain ⟨C,d⟩ := a.drappeau (allowance 1) (by unfold allowance;norm_num)
  let F := fun u : Bool × ℕ =>
    let g := a.atQ N u.1
    let k := u.2
    ‖transformD χ sg u.1 (g.k k) (g.ν k) (if g.odd k then -1 else 1) t *
      (g.rho k x * star (g.rho k y))‖
  have hh : Summable F := by
    refine (summable_prod_of_nonneg (f:=F) (fun _ => norm_nonneg _)).mpr
      ⟨fun h => ?_,(hasSum_fintype _).summable⟩
    let g := a.atQ N h
    exact g.paired32 (d N sf h) hx hy
      (fun k => transformD χ sg h (g.k k) (g.ν k) (if g.odd k then -1 else 1) t)
      hA (fun i hi => e h _ _ _ (g.admissible i hi) (by split <;> norm_num))
  exact hh.subtype _

end Sources31

/-- Both signs and arbitrary log-compact functions.  The cost of a single
fixed test can depend on that test, and is not passed to (8). -/
theorem line32 {Z : ℝ} (hz : lower113 Z)
    {m : DivAt N} {h : ℝ → ℂ} (hm : Measurable h)
    {A : ℝ} (_ha : 0 ≤ A)
    (hh : ∀ u, ‖h u‖ * ((2:ℝ)^boxJ u)^2 ≤ A*(1/4:ℝ)^boxJ u)
    (hx : 0 < x) (hy : 0 < y) :
    Integrable (fun u => h u * unitLine N m u x * star (unitLine N m u y)) := by
  have hz' := hz.1
  let X := priceEntry N m.val x (2*Z)
  let Y := priceEntry N m.val y (2*Z)
  have hp : 0 ≤ X*Y := by unfold X Y priceEntry;positivity
  have meas : Measurable (fun u => h u * unitLine N m u x * star (unitLine N m u y)) := by
    fun_prop
  apply ((int_price m).const_mul (X*Y*A)).mono' meas.aestronglyMeasurable
  filter_upwards with u
  have h₁ : ‖unitLine N m u x‖ ≤ X*2^boxJ u :=
    estimate_eis hx m (by positivity) (zeta31 hz le_rfl u)
  have h₂ : ‖unitLine N m u y‖ ≤ Y*2^boxJ u :=
    estimate_eis hy m (by positivity) (zeta31 hz le_rfl u)
  rw [norm_mul,norm_mul,norm_star,mul_assoc]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))
    (norm_nonneg (h u))).trans
  rw [mul_mul_mul_comm,← sq,mul_left_comm,mul_assoc (X*Y)]
  exact mul_le_mul_of_nonneg_left (hh u) hp

theorem inv_line32 {Z : ℝ} (hz : lower113 Z)
    (hs : sg=1 ∨ sg= -1) (p : Test) (hc : ∀ u, χ (Real.exp u) = p.f u)
    (hx : 0 < x) (hy : 0 < y) (t : ℝ) (m : DivAt N) :
    Integrable (densityLine N χ sg t x y m) := by
  obtain ⟨A,hA,_,e⟩ := transform32 p hc hs t
  exact line32 hz (transform31_meas p hc sg t) hA e hx hy

theorem pos_line32 {Z : ℝ} (hz : lower113 Z)
    {h : ℂ → ℂ} (hh : Adm31 h) (hx : 0 < x) (hy : 0 < y) (m : DivAt N) :
    Integrable (fun u : ℝ => h u * unitLine N m u x * star (unitLine N m u y)) := by
  obtain ⟨C,hC⟩ := hh.2.2
  apply line32 hz (hh.1.continuous.measurable.comp Complex.measurable_ofReal)
    (show 0 ≤ 16*|C| by positivity) _ hx hy
  intro u
  have b := (hC (u:ℂ) (by simp)).trans (le_abs_self _)
  rw [Complex.norm_real,Real.norm_eq_abs] at b
  have g : (2:ℝ)^boxJ u ≤ 2*(1+|u|) := by
    by_cases e : boxJ u = 0
    · rw [e,pow_zero];linarith [abs_nonneg u]
    have he := shell_low u e
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
    linarith
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
    show (4:ℝ)^boxJ u = ((2:ℝ)^boxJ u)^2 by rw [← pow_mul,mul_comm,pow_mul];norm_num,
    mul_assoc,← pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤16))
  rw [mul_left_comm (16:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (pow_le_pow_left₀ (by positivity) g (2+2)).trans
  rw [mul_pow,show (2:ℝ)^(2+2:ℕ) = 16 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (by decide)) (by norm_num)
end Spec

end Estimate
end MX19
