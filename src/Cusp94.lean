import Mode94
import Barrier94
import Strip94
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX94
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n} {l y : ℝ} {f : ℍ → ℂ}
variable {d x : ℝ} {k : ℤ} {u v w : ℝ → ℂ}

theorem growth (e : Eigen37 l f) (p : 0 < (n:ℝ))
    (m : IntegrableOn (mass n f) (Ioi 1)) (k : ℤ) :
    subgrowth (coeff n k (plane40 f)) := by
  intro A ε h
  obtain ⟨s,b,i,r⟩ := small_values m A (ε/n) (by positivity)
  have t := zero_lt_one.trans i
  refine ⟨s,b,?_⟩
  have c : Continuous (row f s) := atPt40 e.cont40 t
  have q := MX93.sq_int ((toneC n k).mul c) p
  simp only [Pi.mul_apply,norm_mul,toneN,one_mul,intervalIntegral.integral_of_le p.le] at q
  rw [coeff,cf,intervalIntegral.integral_of_le p.le]
  apply q.trans_lt
  unfold mass at r
  rw [div_mul_eq_mul_div,one_mul,div_lt_div_iff₀ (by positivity) p] at r
  rwa [mul_comm]

def start (n : ℕ) (l : ℝ) := (n:ℝ) * (|l|+10)
theorem high_start (p : 1 ≤ (n:ℝ)) (l : ℝ) : 1 ≤ start n l :=
  one_le_mul_of_one_le_of_one_le p (by linarith [abs_nonneg l])

theorem potential (p : 0 < (n:ℝ)) (h : k≠0) (t : ℝ) (u : start n l ≤ t) :
    10 ≤ (freq n k ^ 2 - l/t^2)*t^2 := by
  have j : 0 < t := lt_of_lt_of_le (show 0<start n l by unfold start;positivity) u
  have z : 1 ≤ (k:ℝ)^2 := by
    exact_mod_cast (show (1:ℤ) ≤ k^2 from by rcases lt_or_gt_of_ne h with r|r <;> nlinarith)
  have a : |l|+10 ≤ t/n := (le_div_iff₀ p).mpr (by rw [mul_comm];exact u)
  have b : 10 + l ≤ (t/n)^2 := by
    have i : 1 ≤ t/n := by linarith [abs_nonneg l]
    nlinarith [le_abs_self l]
  rw [sub_mul,div_mul_cancel₀ l (by positivity),le_sub_iff_add_le]
  rw [show freq n k ^ 2 * t^2 = ((k:ℝ)^2*(2*π)^2)*(t/n)^2 by unfold freq;ring]
  exact b.trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le z
    (by nlinarith [Real.pi_gt_three])))

theorem uniform_mode (p : 1 ≤ (n:ℝ)) (e : Eigen37 l f)
    (m : IntegrableOn (mass n f) (Ioi 1))
    (period : ∀ y, 0 < y → Function.Periodic (row f y) n)
    (vanish : ∀ y, 0 < y → (∫ x in (0:ℝ)..n, row f y x) = 0)
    (k : ℤ) (hy : start n l ≤ y) :
    y^2*‖coeff n k (plane40 f) y‖ ≤
      (start n l)^2*‖coeff n k (plane40 f) (start n l)‖ := by
  have i := zero_lt_one.trans_le p
  have j := high_start p l
  by_cases h : k = 0
  · subst k
    have z (s : ℝ) (a : 1 ≤ s) : coeff n 0 (plane40 f) s = 0 := by
      simpa [coeff,cf,tone,freq,row] using vanish s (zero_lt_one.trans_le a)
    simp [z _ (j.trans hy),z _ j]
  exact compare j (fun _ => dy e i k) (modeEq e i k period)
    (potential i h) (growth e i m k) y hy
end MX94
