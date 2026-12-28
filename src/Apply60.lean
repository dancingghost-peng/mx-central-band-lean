import Scale60
import Join60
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
open MX48
def poly (H m : ℕ) := ⌊Real.log H ^ m⌋₊
theorem poly_range (m : ℕ) : ∀ᶠ H : ℕ in atTop, 0 < poly H m ∧ 2*(poly H m:ℝ) ≤ speed H := by
  filter_upwards [grow (by unfold dust;norm_num : 0 < dust) 2 m,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with H h he
  change 1 ≤ Real.log H at he
  simp only [Real.rpow_zero,mul_one] at h
  exact ⟨Nat.floor_pos.mpr (one_le_pow₀ he),
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ Real.log H ^ m))
      (by norm_num : (0:ℝ) ≤ 2)).trans h⟩

theorem square60 :
    ∃ C₀ D : ℝ, 0 ≤ C₀ ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {i d X W L : ℕ} (f : MX57.Frame H i d) (hw : 0 < W) (κ : Key)
        (hx : H ≤ X) (_ : X < 2*H) (_ : MX57.Good H i) (_ : 0 < L)
        (hl : 2*(L:ℝ) ≤ speed H),
      let s := rowSeven f hw κ hx (reach H i d L) (bandPrimes X L) (actual_primes f hl X)
      s.Original H →
      ‖s.square‖ ≤ C₀*(H:ℝ)^(-save)*reference (nomQ H)
        (nomK H (rowF f) (rowZ H i)) (J H i) + D/(H:ℝ)^32 := by
  obtain ⟨C₀,D,hc,hd,h⟩ := row60
  refine ⟨C₀,D,hc,hd,?_⟩
  filter_upwards [h,slow] with H h h'
  intro i d X W L f hw κ hx hu hg hp hl s o
  rw [←s.square_eq,←row_j f]
  exact h f hw κ hx hu (actual_aux f h' hl X) hg (reach_le f hp) (band_size hl) o

end MX60
