import Cusp95
import EndPNT45
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX95
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n} {l y : ℝ} {f : ℍ → ℂ}
open MX90

def qs (Q : ℕ) := (Finset.Icc Q (2*Q)).filter Nat.Prime
def mass (Q : ℕ) := ∑ q ∈ qs Q, (q:ℝ)

theorem mass_lower : ∀ᶠ Q : ℕ in atTop,
    (1/10:ℝ)*(Q:ℝ)^2 ≤ mass Q * Real.log Q := by
  filter_upwards [many44 pnt44_unconditional,eventually_ge_atTop 1] with Q u v
  have sub : aux44 Q ⊆ qs Q := by
    intro q h
    obtain ⟨i,p,_⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.Ico_subset_Icc_self i,p⟩
  have h : (aux44 Q).card * (Q:ℝ) ≤ mass Q := by
    calc
      _ = ∑ _ ∈ aux44 Q, (Q:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ q ∈ aux44 Q, (q:ℝ) := Finset.sum_le_sum fun q h =>
        Nat.cast_le.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).1
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
  have g := mul_le_mul_of_nonneg_right h (Real.log_nonneg (show 1 ≤ (Q:ℝ) by exact_mod_cast v))
  linarith [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) Q)]

theorem exceeds {a : ℝ} (h : a < 2) {C : ℝ} (c : 0 < C) :
    ∀ᶠ Q : ℕ in atTop, C*(Q:ℝ)^a < mass Q := by
  have l := (isLittleO_log_rpow_atTop (sub_pos.mpr h)).bound (show 0 < 1/(20*C) by positivity)
  filter_upwards [mass_lower,tendsto_natCast_atTop_atTop.eventually l,eventually_ge_atTop 1] with Q g t v
  have j : 1 ≤ (Q:ℝ) := by exact_mod_cast v
  have i : 0 < (Q:ℝ) := lt_of_lt_of_le zero_lt_one j
  have k := Real.log_nonneg j
  rw [norm_of_nonneg k,norm_of_nonneg (by positivity),one_div,inv_mul_eq_div] at t
  have y := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 20*C)).mp t)
    (show 0 ≤ (Q:ℝ)^a by positivity)
  rw [← Real.rpow_add i,sub_add_cancel,Real.rpow_two] at y
  by_contra! b
  linarith [mul_le_mul_of_nonneg_right b k,sq_pos_of_pos i]
end MX95
