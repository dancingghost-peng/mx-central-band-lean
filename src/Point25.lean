import Count25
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

variable {q X H P s M r : ℕ} {D S : Finset ℕ} {G W Y Z U T V : ℝ} {p : Test}
variable {f : NewLevel q} {B : MX18.Box q P r Y Z D S p}

theorem base_cap (z : soft H U) (hx : X ≤ H^4) (ht : 1 ≤ T)
    {L : ℕ} (hl : (L:ℝ) ≤ U) (hg : 0 ≤ G) (hw : 0 ≤ W)
    (hu : G ≤ U*T^184) (hw' : W ≤ U) : pointCap X L G W ≤ U^8*T^184 := by
  have h := z.big
  have h₀ := z.1
  have h₁ : 0 ≤ ∑' c, invsq c := tsum_nonneg fun c => by unfold invsq; positivity
  have h₂ := z.max hx
  have h₃ := z.2.2.1
  have h₄ := z.2.1
  have := floorT_pos
  unfold pointCap
  rw [div_eq_mul_inv]
  apply le_trans (b:= (U*T^184+U*(U*T^184)*U+2*U*U^2*U*(U*T^184))*U)
  · gcongr
  have hl' : U + U^3 + 2*U^5 ≤ U^7 := by
    have he : 4 ≤ U^2 := by nlinarith
    have hu' : U ≤ U^5 := by simpa using pow_le_pow_right₀ h (by decide : 1 ≤ 5)
    have h₅ : U^3 ≤ U^5 := pow_le_pow_right₀ h (by decide)
    have hs := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ U^5)
    linarith only [hu',h₅,hs]
  exact (le_of_eq (by ring : _ = (U+U^3+2*U^5)*(T^184*U))).trans
    ((mul_le_mul_of_nonneg_right hl' (by positivity)).trans (le_of_eq (by ring)))

def priceK (U T V : ℝ) := U^16*T^184*V^16
theorem price_mon (z : soft H U) (ht : 1 ≤ T) (hv : 1 ≤ V)
    {a : ℕ} (ha : a ≤ 16) : U^a*T^184 ≤ priceK U T V :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ z.big ha) (by positivity : 0 ≤ T^184)).trans
    (le_mul_of_one_le_right (by have := z.big; positivity) (one_le_pow₀ hv))
theorem kernel_cap (z : soft H U) (ht : 1 ≤ T) (hv : 1 ≤ V)
    (hN : B.N ≤ H^4) (hl : (B.L:ℝ)+1 ≤ U) (hu : (B.U:ℝ) ≤ U)
    (htest : testCost p p.dual f.C ≤ U^4*T^184*V^16) :
    ng f B * (B.U:ℝ)^2 ≤ priceK U T V := by
  have h := z.big
  have h₁ : (32:ℝ) ≤ U := by linarith [z.1]
  have h₂ := z.max hN
  have h₃ := z.2.1
  have := floorT_pos
  have := cost_pos p p.dual f.C
  unfold ng
  rw [abs_of_nonneg (by positivity),div_eq_mul_inv]
  apply le_trans (b:= U*U*U*U*(U^4*T^184*V^16)*U*U^2)
  · gcongr
  exact (le_of_eq (by ring : _ = U^11*T^184*V^16)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h (by decide : 11 ≤ 16)) (by positivity)) (by positivity))

end Estimate
end MX19
