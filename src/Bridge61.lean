import Norm61
open Finset
noncomputable section
namespace MX61
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX52A MX59 MX60
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 16000

/-- An additional W prefix from lowering .536 to .505 is in the B interval. -/
theorem addedW {a : ℝ} (lo : 505/1000 < a) (hi : a ≤ 536/1000) :
    4625/10000 < a ∧ a < 5375/10000 := by constructor <;> linarith

/-- A T gain places one of the two actual prefixes in B. -/
theorem addedT {a z : ℝ} (lo : 505/1000 < min a (1-a+z))
    (hi : min a (1-a+z) ≤ 536/1000) :
    (4625/10000 < a ∧ a < 5375/10000) ∨
    (4625/10000 < 1-a+z ∧ 1-a+z < 5375/10000) := by
  have ht := addedW lo hi
  rcases le_total a (1-a+z) with h|h
  · rw [min_eq_left h] at ht; exact Or.inl ht
  rw [min_eq_right h] at ht; exact Or.inr ht

theorem route_b {a z : ℝ} (az : a ≤ 538/1000) (j : 80/1000 ≤ z) :
    let f := a - 1/2
    (2*f ≤ z-4/1000 ∧ 5*f/2+z ≤ 1/4-15/10000) ∨
    (10*f ≤ a-158/1000 ∧ 4*f ≤ z-15/10000) := by
  dsimp
  by_cases h : z ≤ 1535/10000
  · left; constructor <;> linarith
  right; constructor <;> linarith

theorem thresholdT {a z : ℝ} (hz : z < 24/100) (ht : a+3*z < 128/100) :
    MX59.Range59 (min a (1-a+z)-1/2) z := by
  constructor <;> linarith [min_le_left a (1-a+z)]

theorem thresholdW {a z : ℝ} (h : 2*a-z < 99980/100000) (h' : 5*a+z < 299900/100000) :
    2*a-1-z+3/100000 < -17/100000 ∧
    5*a/2+z/2-3/2+3/100000 < -47/100000 := by constructor <;> linarith

/-- Corrected H and N exponents for the second line of Lichtman (1.9). -/
theorem short_scale {ν θ : ℝ} (e : θ = 7/32) (_l : 0 ≤ ν) (h : ν ≤ 13/100) :
    1/2+2*θ+(1-2*θ)/2 = 1+θ ∧
    2+2*θ+4*(1-θ)+2*(1-2*θ) = 8-6*θ ∧
    (1+θ)+(8-6*θ)*ν+6*ν-2*(1+4*ν) ≤ -1/800 ∧
    -1+θ+6*ν ≤ -1/800 := by
  subst θ
  refine ⟨by norm_num,by norm_num,?_,?_⟩ <;> linarith

/-- Scale cancellation after the second Cauchy. A first-factor bound of
    (R/C)NK and target C Q K J² give exactly N⁴. -/
theorem cauchy_price {Q C K J M b D : ℝ} (hq : 0 < Q) (hc : 0 < C)
    (hk : 0 < K) (hj : 0 < J) (hm : 0 < M) (hkm : K ≤ 4*M) (hb : 0 ≤ b)
    (p : ℝ) (hp : p ≤ b*(K/(C*M))*(C*Q*K*J^2)+D) :
    let N := K*J
    let R := N/Q
    (R/C)*N*K*p ≤ (4*b/C)*N^4+(R/C)*N*K*D := by
  dsimp
  have hv : K/(C*M) ≤ 4/C := by field_simp;linarith
  calc
    _ ≤ (K*J/Q/C)*(K*J)*K*(b*(4/C)*(C*Q*K*J^2)+D) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply hp.trans;gcongr
    _ = _ := by field_simp

#print axioms cauchy_price
#print axioms zero61
#print axioms normalized61
end MX61
