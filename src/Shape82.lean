import Money82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

variable {q₀ n₀ C D R S₀ T : ℝ}
theorem mid (hq : 1≤q₀) (hn : 1≤n₀) (ht : 1≤T) (hx : (X:ℝ)≤2*q₀^2)
    (hc : 1≤C) (hc' : C≤q₀) (hd : 1≤D) (hd' : D≤q₀)
    (hr : 1≤R) (hr' : R≤2*n₀^2) (hs : 1≤S₀) (hs' : S₀≤2*n₀^2) :
    shiftFee X C D (n₀^4*T) R S₀ ≤ 38 * q₀^2 * n₀^8 * T := by
  have hy : R*S₀ + n₀^4*T ≤ 5*n₀^4*T := by
    have hm : R*S₀ ≤ (2*n₀^2)*(2*n₀^2) := by gcongr
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0≤n₀^4)]
  have he : C + R*D ≤ 3*n₀^2*q₀ := by
    have hm : R*D ≤ 2*n₀^2*q₀ := by gcongr
    linarith [le_mul_of_one_le_left (by positivity : 0≤q₀) (one_le_pow₀ hn (n:=2))]
  unfold shiftFee
  apply le_trans (b:=q₀*(2*n₀^2)*(5*n₀^4*T)*(3*n₀^2*q₀) +
    2*q₀^2*(2*n₀^2)*(n₀^4*T)*(2*n₀^2))
  · gcongr
  exact le_of_eq (by ring)

theorem tail (hq : 1≤q₀) (hn : 1≤n₀) (ht : 1≤T)
    (hc : 1≤C) (hc' : C≤q₀) (hd : 1≤D) (hd' : D≤q₀)
    (hr : 1≤R) (hr' : R≤2*n₀^2) (hs : 1≤S₀) (hs' : S₀≤2*n₀^2) :
    tailFee C D (n₀^4*T) R S₀ ≤ 8*q₀^3*n₀^5*T + 2*q₀^2*n₀^6*T := by
  have hy : R*S₀ + n₀^4*T ≤ 5*n₀^4*T := by
    have hm : R*S₀ ≤ (2*n₀^2)*(2*n₀^2) := by gcongr
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0≤n₀^4)]
  have hsq : Real.sqrt (R*(R*S₀+n₀^4*T)) ≤ 4*n₀^3*T := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    apply le_trans (b:=2*n₀^2*(5*n₀^4*T))
    · gcongr
    rw [mul_pow]
    apply le_trans (b:=(4*n₀^3)^2*T)
    · linarith [show 0≤n₀^6*T by positivity]
    gcongr
    exact le_self_pow₀ ht (by decide)
  unfold tailFee
  apply le_trans (b:=q₀^2*q₀*(2*n₀^2)*(4*n₀^3*T)+q₀^2*(n₀^4*T)*(2*n₀^2))
  · gcongr
  exact le_of_eq (by ring)

end MX82

