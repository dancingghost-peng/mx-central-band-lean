import Actual59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

/-- A normalized signed progression, before the second frequency truncation.
All constraints refer to physical parameters, not to a Fourier error. -/
structure Row (H : ℕ) where
  k : ℕ
  P : ℕ
  B : ℕ
  A : ℤ
  D : ℤ
  a : ℤ
  r : ℤ
  V : ℤ
  u : ℤ
  σ : ℝ
  Y : ℝ
  y : ℝ
  L : ℝ
  R : ℝ
  J : Finset ℤ
  S : Finset ℤ
  F : ℤ → ℂ
  p : Ax
  hk : 0 < k
  hp : 0 < P
  hr : IsCoprime (r*V*B) ((k*P:ℕ):ℤ)
  hb : B.Coprime (k*P)
  hu : (P:ℤ) ∣ r*V*B*u-a
  hy : 0 < Y
  low : 1 ≤ 2*y
  high : y ≤ 5
  sm : p.Small L
  pos : 0 < R
  cut : ∀ i ∉ J, R ≤ |(i:ℝ)|
  out : ∀ t : ℤ, t ∉ S → (p.test y).f ((t+k*σ)/Y) = 0
  samples : ∀ t ∈ S, IsCoprime (position k a r V B t) ((k*P:ℕ):ℤ) →
    record r V A (position k a r V B t) (k*P) D (F t) ((p.test y).f ((t+k*σ)/Y))
  height : Y ≤ (H:ℝ)^2
  period : ((k*P:ℕ):ℝ)/Y ≤ (H:ℝ)^5
  speed : L ≤ (H:ℝ)^(1/1000000000:ℝ)
  cutoff : (((k*P:ℕ):ℝ)/Y)*(H:ℝ)^(2/1000000000:ℝ) ≤ R

variable {H : ℕ}
def Row.uncut (v : Row H) := original v.k v.P v.B v.a v.r v.V v.S v.F
def Row.dual (v : Row H) :=
  freq (v.p.test v.y) v.Y v.σ v.k v.P v.u (-v.A*v.D*Nat.gcdA v.B (v.k*v.P))
def Row.error (v : Row H) := v.uncut - ∑ i ∈ v.J, v.dual i

theorem ratio_power {h c L R : ℝ} (hh : 1 ≤ h) (hc : 0 < c) (hl : 0 < L)
    (hr : 0 < R) (hv : L ≤ h^(1/1000000000:ℝ))
    (ht : c*h^(2/1000000000:ℝ) ≤ R) (m : ℕ) (hm : 100000000000 ≤ m) :
    (L*c/R)^m ≤ 1/h^100 := by
  have hp := zero_lt_one.trans_le hh
  have e : L*c/R ≤ h^(-1/1000000000:ℝ) := by
    rw [div_le_iff₀ hr]
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
    rw [mul_left_comm,mul_comm L,←Real.rpow_add hp]
    norm_num
    exact mul_le_mul_of_nonneg_left hv hc.le
  apply (pow_le_pow_left₀ (by positivity) e m).trans
  rw [←Real.rpow_mul_natCast hp.le,one_div]
  have hm' : (100000000000:ℝ) ≤ m := by exact_mod_cast hm
  rw [←Real.rpow_natCast,←Real.rpow_neg hp.le]
  apply Real.rpow_le_rpow_of_exponent_le hh
  push_cast;linarith

end MX59
