import Cutoff49
import Block48
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open MX19.Estimate MX19.Estimate.Spec
open Real

def α : ℝ := 1/100000000000
def β : ℝ := 1/10000000000

theorem room :
    ∀ᶠ H : ℕ in atTop,
      (80*π)^2*128*(logScale H)^20*((H:ℝ)^α * (H:ℝ)^β) ≤ (slack (δ/3) H)^2 := by
  let γ := δ/3/600*2-(α+β)
  have hg : 0 < 600*γ := by unfold γ α β δ; norm_num
  filter_upwards [slow_log hg ((80*π)^2*128*2^20) 20,eventually_ge_atTop 2] with H hs hh
  have h : (2:ℝ) ≤ H := by exact_mod_cast hh
  have hp : (0:ℝ) < H := by linarith
  have hv : (logScale H)^20 ≤ (2*log H)^20 := by
    apply pow_le_pow_left₀ (log_nonneg (by linarith : (1:ℝ) ≤ 2*H))
    rw [log_mul (by norm_num) hp.ne']
    linarith [log_le_log (by norm_num : (0:ℝ)<2) h]
  calc
    _ ≤ (80*π)^2*128*(2*log H)^20*((H:ℝ)^α * (H:ℝ)^β) := by gcongr
    _ = ((80*π)^2*128*2^20*(log H)^20)*((H:ℝ)^α * (H:ℝ)^β) := by rw [mul_pow (2:ℝ) (log H),mul_assoc _ ((2:ℝ)^20)]
    _ ≤ slack (600*γ) H * ((H:ℝ)^α * (H:ℝ)^β) := by gcongr
    _ = _ := by
      unfold slack
      rw [← rpow_add hp,← rpow_add hp,← rpow_mul_natCast hp.le]
      congr 1
      unfold γ
      push_cast
      ring

theorem ratio_bound {M K J P Q X U Z Y a b : ℝ}
    (hm : 0 < M) (hk : 0 < K) (hj : 0 < J) (hp : 0 < P) (hq : 0 < Q) (hx : 0 < X)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ Y)
    (h₁ : U*M ≤ Q*a) (h₂ : Y*Q ≤ K*P*b) (h₃ : Z ≤ 4*J*U) (h₄ : J^2 ≤ P) :
    X*Z*Y / (K*P)^2 ≤ 4*X/(M*(K*J))*(a*b) := by
  have hs : Z*Y*M ≤ 4*J*(K*P)*(a*b) := by
    apply le_of_mul_le_mul_right _ hq
    calc
      _ ≤ (4*J*U)*Y*M*Q := by gcongr
      _ = 4*J*(U*M)*(Y*Q) := by ring
      _ ≤ 4*J*(Q*a)*(K*P*b) := by gcongr
      _ = _ := by ring
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = X*K*J*(Z*Y*M) := by ring
    _ ≤ X*K*J*(4*J*(K*P)*(a*b)) := by gcongr
    _ = (4*X*(a*b)*K^2*P)*J^2 := by ring
    _ ≤ (4*X*(a*b)*K^2*P)*P := by gcongr
    _ = _ := by ring

def center (X Z Y C : ℝ) := sqrt (X*Z*Y)/C
theorem actual_max {H : ℕ} {M K J P Q X U Z Y : ℝ}
    (hh : 2 ≤ H) (hr : (80*π)^2*128*(logScale H)^20*((H:ℝ)^α * (H:ℝ)^β) ≤
      (slack (δ/3) H)^2)
    (hm : 0 < M) (hk : 0 < K) (hj : 0 < J) (hp : 0 < P) (hq : 0 < Q) (hx : 0 < X)
    (hy : 0 < Y) (hz : 0 < Z) (hX : X ≤ 2*H)
    (hs : (H:ℝ)/(logScale H)^20 ≤ 16*(M*(K*J)))
    (h₁ : U*M ≤ Q*(H:ℝ)^α) (h₂ : Y*Q ≤ K*P*(H:ℝ)^β) (h₃ : Z ≤ 4*J*U)
    (h₄ : J^2 ≤ P) :
    80*π*center X Z Y (K*P) ≤ slack (δ/3) H := by
  have hl : 0 < logScale H := log_pos (by
    have : (2:ℝ) ≤ H := by exact_mod_cast hh
    linarith)
  have ht : 4*X/(M*(K*J)) ≤ 128*(logScale H)^20 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hs
    linarith
  refine le_of_sq_le_sq ?_ (by unfold slack; positivity)
  rw [mul_pow,center,div_pow,sq_sqrt (by positivity)]
  apply le_trans _ hr
  rw [mul_assoc ((80*π)^2),mul_assoc ((80*π)^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (ratio_bound hm hk hj hp hq hx (by positivity) (by positivity) hy.le h₁ h₂ h₃ h₄).trans
    (mul_le_mul_of_nonneg_right ht (by positivity))
end MX49
