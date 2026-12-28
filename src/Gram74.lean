import Sign74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

variable {ι κ Ω : Type}

/-- Sum the Hermitian form on a finite common support before taking norms. -/
theorem gram (s : Finset Ω) (t : Finset ι) (u : Finset κ)
    (a : ι → Ω → ℂ) (b : κ → Ω → ℂ) :
    (∑ x ∈ s, (∑ i ∈ t, a i x)*conj (∑ j ∈ u, b j x)) =
      ∑ i ∈ t, ∑ j ∈ u, ∑ x ∈ s, a i x * conj (b j x) := by
  simp only [map_sum]
  simp_rw [sum_mul_sum]
  rw [sum_comm (s:=s) (t:=t)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem gram_norm (s : Finset Ω) (t : Finset ι) (a : ι → Ω → ℂ) :
    (∑ x ∈ s, ‖∑ i ∈ t, a i x‖^2) ≤
      ∑ i ∈ t, ∑ j ∈ t, ‖∑ x ∈ s, a i x * conj (a j x)‖ := by
  have he := gram s t t a a
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_sum] at he
  apply le_trans (b:=‖∑ i ∈ t, ∑ j ∈ t, ∑ x ∈ s, a i x * conj (a j x)‖)
  · rw [←he,Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  exact (norm_sum_le ..).trans (sum_le_sum fun _ _ => norm_sum_le ..)

theorem gram_weight (s : Finset Ω) (t : Finset ι) (u : Finset κ)
    (a : ι → Ω → ℂ) (b : κ → Ω → ℂ) (v : ι → ℂ) (w : κ → ℂ) :
    ‖∑ x ∈ s, (∑ i ∈ t, v i*a i x) * conj (∑ j ∈ u, w j*b j x)‖ ≤
      ∑ i ∈ t, ∑ j ∈ u, ‖v i‖ * ‖w j‖ * ‖∑ x ∈ s, a i x * conj (b j x)‖ := by
  rw [gram s t u (fun i x => v i*a i x) (fun j x => w j*b j x)]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i _
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro j _
  have he : (∑ x ∈ s, v i * a i x * conj (w j * b j x)) =
      v i * conj (w j) * ∑ x ∈ s, a i x * conj (b j x) := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [map_mul];ring
  rw [he,norm_mul,norm_mul,RCLike.norm_conj]

end MX74
