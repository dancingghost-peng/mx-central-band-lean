import Tensor60
import Cut60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000
namespace Scene
variable (s : Scene)

/-- The actual enlarged positive second square, with c inside the norm. -/
def second : ℝ := ∑ k ∈ s.K.span, ∑ n ∈ s.places, ∑ r ∈ (both s.R).erase 0,
  s.K.val k * one.bump ((n:ℝ)/s.N.n) * ‖s.amplitude r k n‖^2

theorem second_eq : (s.second:ℂ) = s.complete+s.determinantZero := by
  rw [←s.split_det,s.weave_eq,second]
  conv_rhs =>
    arg 2
    ext u
    rw [atPair]
  symm
  rw [sum_comm]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  apply sum_congr rfl;intro k _
  rw [sum_comm]
  apply sum_congr rfl;intro n _
  rw [s.hermitian]
  simp only [outer,Complex.ofReal_pow]

theorem second_nonneg : 0 ≤ s.second := by
  refine sum_nonneg (fun k _ => sum_nonneg (fun n _ => sum_nonneg (fun r _ => ?_)))
  exact mul_nonneg (mul_nonneg (ContDiffBump.nonneg _) (ContDiffBump.nonneg _)) (sq_nonneg _)
end Scene

open MX48
theorem second60 :
    ∃ C₀ D : ℝ, 0 ≤ C₀ ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {i d X W L : ℕ} (f : MX57.Frame H i d) (hw : 0 < W) (κ : Key)
        (hx : H ≤ X) (_ : X < 2*H) (_ : MX57.Good H i) (_ : 0 < L)
        (hl : 2*(L:ℝ) ≤ speed H),
      let s := rowSeven f hw κ hx (reach H i d L) (bandPrimes X L) (actual_primes f hl X)
      s.Original H →
      ‖(s.second:ℂ)-s.determinantZero‖ ≤ C₀*(H:ℝ)^(-(1/5000:ℝ))*reference (nomQ H)
        (nomK H (rowF f) (rowZ H i)) (J H i) + D/(H:ℝ)^31 := by
  obtain ⟨C₀,D,hc,hd,h⟩ := full60
  refine ⟨C₀,D,hc,hd,?_⟩
  filter_upwards [h] with H h
  intro i d X W L f hw κ hx hu hg hp hl s o
  rw [s.second_eq,add_sub_cancel_right]
  exact h f hw κ hx hu hg hp hl o

end MX60
