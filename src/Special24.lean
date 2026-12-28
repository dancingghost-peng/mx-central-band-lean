import Scaled24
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


/-- DLMF 10.9.4 after dividing the angle integral by π.
The second equality for the prefactor uses DLMF 5.4.4. -/
structure PoissonJ where
  factor : ℝ → ℝ → ℂ
  angle : ℝ → ℝ → ℂ
  unit : ∀ t x, 0 < x → x < π → ‖angle t x‖ = 1
  gamma : ∀ y t, 0 < y → ‖factor y t‖^2 = Real.cosh (2*(π*t))
  formula : ∀ y t : ℝ, 0 < y → besselJ (2*Complex.I*t) (4*π*y) =
    factor y t / π * ∫ x in Set.Ioo (0:ℝ) π,
      (Real.cos (4*π*y*Real.cos x):ℂ) * angle t x

theorem PoissonJ.bound (a : PoissonJ) : Jinput 2 := by
  intro y t hy
  have hp := Real.pi_pos
  have hb : ‖a.factor y t‖ ≤ 2*Real.cosh (π*t) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [a.gamma _ _ hy,Real.cosh_two_mul]
    nlinarith [sq_nonneg (Real.cosh (π*t)),Real.cosh_sq_sub_sinh_sq (π*t)]
  have hi : ‖∫ x in Set.Ioo (0:ℝ) π,
      (Real.cos (4*π*y*Real.cos x):ℂ) * a.angle t x‖ ≤ π := by
    have he : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Ioo (0:ℝ) π) :=
      integrableOn_const (by simp)
    have hv : (∫ _ in Set.Ioo (0:ℝ) π, (1:ℝ)) = π := by
      simp [Real.volume_real_Ioo,hp.le]
    apply le_trans _ hv.le
    apply norm_integral_le_of_norm_le he
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a:=0) (b:=π))] with x hx
    rw [norm_mul,a.unit _ _ hx.1 hx.2,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  rw [a.formula y t hy,norm_mul,norm_div,Complex.norm_of_nonneg hp.le]
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ ‖a.factor y t‖/π)).trans
    (by rw [div_mul_cancel₀ _ hp.ne']; exact hb)

/-- Squared decomposition of (3.11). w accounts for the change of
ambient level and xi for the oldvector coefficients in (3.10). -/
theorem old_from_factors {I : Finset ℕ} {M R : ℕ} {C u : ℝ} {c ξ : ℕ → ℕ → ℂ}
    (hr : 0 < R) (hd : M ∣ R) (hc : 0 ≤ C)
    (hu' : u ≤ 1/(R:ℝ))
    (eqn : ∀ i ∈ I, ∀ b ∈ M.divisors, ‖c i b‖^2 = u*((b:ℝ)^2/M)*‖ξ i b‖^2)
    (xi : ∀ i ∈ I, ∀ b ∈ M.divisors, ‖ξ i b‖^2 ≤ C^2*((M:ℝ)/b)^(7/32:ℝ)) :
    Old I M R C c := by
  refine ⟨hr,hd,hc,?_⟩
  intro i hi b hb
  rw [eqn i hi b hb]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hu' (by positivity : 0 ≤ (b:ℝ)^2/M))
    (xi i hi b hb) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)
end Estimate
end MX19
