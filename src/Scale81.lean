import Supply81
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

theorem scale_price (hn : 0<N) (hu : 0≤U) (hm : 0<m) {R : ℝ} (hr : 1≤R)
    (hx : U ≤ N*R) (hy : 1+2*U/N ≤ R) :
    rawPrice N m U ≤ (1024 * R^3*tau m)*(N:ℝ)^6*(1/m + 1/N) := by
  have ht := MX73.tau_one hm
  have hp : (0:ℝ)<N := by positivity
  have hm' : (0:ℝ)<m := by positivity
  have ha : number N m U ≤
      (4*(N:ℝ)^2 + 16*(N*R)*(N:ℝ)^2*tau m/m) * (8*(N:ℝ)^2*(N*R)) := by
    unfold number;gcongr
  rw [rawPrice]
  apply le_trans (b:=2*(8*(N*R)*(16*(N:ℝ)^2*(N*R)^2)) +
    2*(4*R*((4*(N:ℝ)^2 + 16*(N*R)*(N:ℝ)^2*tau m/m) * (8*(N:ℝ)^2*(N*R)))))
  · have hz : 0≤number N m U := by unfold number;positivity
    gcongr
  have h₁ : (N:ℝ)^5*R^2 ≤ (N:ℝ)^5*R^3*tau m := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) ht)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) (by positivity)
  have h₂ := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ (N:ℝ)^5*R^3) ht
  calc
    _ = 256*((N:ℝ)^5*R^3) + 256*((N:ℝ)^5*R^2) + 1024*R^3*tau m*(N:ℝ)^6/m := by ring
    _ ≤ 1024*((N:ℝ)^5*R^3*tau m) + 1024*R^3*tau m*(N:ℝ)^6/m := by
      apply add_le_add_left
      linarith only [h₁,h₂,show (0:ℝ) ≤ (N:ℝ)^5*R^3*tau m by positivity]
    _ = _ := by field_simp <;> ring

end MX81

