import Shift96
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX96
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 44000
variable {n N i x y : ℕ} {sf : Squarefree n} {l : ℝ} {f : ℍ → ℂ} {s : Seeds32} {h : Bool} {sg : ℤ}
attribute [local irreducible] code32 origin32 key32
open MX90

variable {H : ℝ → ℂ} {σ : ℂ}

/-- Only a compact-argument, single special function bound at large order. -/
def Local (F : ℂ → (ℝ → ℂ) → Prop) :=
  ∀ K : Set ℝ, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ev G}, F ev G → 1 ≤ ‖ev‖ →
      ∀ x ∈ K, ‖phys G x‖ * Real.sqrt (Real.sqrt ‖ev‖) ≤ C

theorem price {F : ℂ → (ℝ → ℂ) → Prop} (t : Geometric42 H)
    (p : Local F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {ev G}, F ev G → ∀ _ : Radial σ ev G,
      ∀ j : ℕ, ((2:ℝ)^j)^2 ≤ ‖ev‖ →
      ‖mell42 H G‖ * ((2:ℝ)^j)^2 ≤ A*(3/4:ℝ)^j := by
  let W := shifted σ (phys H)
  have g : Continuous W ∧ HasCompactSupport W := shifted_good t σ
  obtain ⟨C,c,d⟩ := p (tsupport W) g.2
  let A := ∫ x, ‖W x‖ * C
  have i : Integrable (fun x => ‖W x‖ * C) := (g.1.integrable_of_hasCompactSupport g.2).norm.mul_const C
  refine ⟨A,integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) c),?_⟩
  intro ev G a r j b
  have h : 1 ≤ ‖ev‖ := le_trans (one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) b
  let V := Real.sqrt (Real.sqrt ‖ev‖)
  have u : ‖MX19.Estimate.pair W (phys G)‖ * V ≤ A := by
    have z : ‖MX19.Estimate.pair W (phys G) * (V:ℂ)‖ ≤ A := by
      rw [MX19.Estimate.pair,← integral_mul_const]
      apply norm_integral_le_of_norm_le i
      filter_upwards with x
      rw [norm_mul,norm_mul,Complex.norm_of_nonneg (show 0 ≤ V by unfold V;positivity),mul_assoc]
      by_cases m : W x = 0
      · rw [m,norm_zero,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (d a h x (subset_tsupport W m)) (norm_nonneg _)
    rwa [norm_mul,Complex.norm_of_nonneg (show 0 ≤ V by unfold V;positivity)] at z
  unfold W at u
  rw [radial_shift t r,norm_mul,mul_comm ‖ev‖] at u
  have vb : Real.sqrt ((2:ℝ)^j) ≤ V :=
    Real.sqrt_le_sqrt ((Real.le_sqrt (by positivity) (by positivity)).mpr b)
  have k : 1 ≤ V*(3/4:ℝ)^j := by
    apply le_trans _ (mul_le_mul_of_nonneg_right vb (by positivity))
    have z : (1:ℝ) ≤ (Real.sqrt (2^j) * (3/4:ℝ)^j)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,mul_comm j,pow_mul,← mul_pow]
      exact one_le_pow₀ (by norm_num)
    nlinarith [show 0 ≤ Real.sqrt ((2:ℝ)^j)*(3/4:ℝ)^j by positivity]
  calc
    _ ≤ ‖mell42 H G‖ * ‖ev‖ := mul_le_mul_of_nonneg_left b (norm_nonneg _)
    _ ≤ ‖mell42 H G‖ * ‖ev‖ * (V*(3/4:ℝ)^j) := le_mul_of_one_le_right (by positivity) k
    _ ≤ _ := by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right u (by positivity)
end MX96
