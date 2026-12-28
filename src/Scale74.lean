import Energy74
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

def height (d r : ℕ) : ℝ := 1+log (d*lim r:ℝ)
def base (M N d : ℕ) : ℝ := (M:ℝ)*N/d
def cap (N d r : ℕ) := 18*(r:ℝ)^2*height d r*(N/(d:ℝ))

theorem height_le (hd : 0 < d) (hr : 0 < r) : 1+log d ≤ height d r := by
  have h : (1:ℝ) ≤ lim r := by exact_mod_cast (show 0 < lim r by unfold lim;positivity)
  exact add_le_add_right (log_le_log (by positivity) (le_mul_of_one_le_right (by positivity) h)) _

theorem hlo (hd : 0 < d) (hr : 0 < r) : 1 ≤ height d r :=
  le_trans (le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hd : 1 ≤ (d:ℝ)))) (height_le hd hr)

theorem bill_le (hd : 0 < d) (hr : 0 < r) (hn : d ≤ N) :
    bill (2*N) d (lim r) ≤ cap N d r := by
  have h1 := hlo hd hr
  have h2 : 1 ≤ (N:ℝ)/d := (one_le_div (by positivity)).mpr (by exact_mod_cast hn)
  have h3 : 1 ≤ (r:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hr)
  unfold bill cap
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
  have he : (lim r:ℝ) = 4*r^2 := by unfold lim;push_cast;ring
  rw [he]
  have h4 := mul_le_mul_of_nonneg_left (height_le hd hr) (by positivity : 0 ≤ 4*(4*(r:ℝ)^2))
  have ha := le_mul_of_one_le_left (by positivity : 0 ≤ 2*((N:ℝ)/d)) (one_le_mul_of_one_le_of_one_le h3 h1)
  have hb := le_mul_of_one_le_right (by have : 0 < height d r := zero_lt_one.trans_le h1; positivity :
    0 ≤ 4*(4*(r:ℝ)^2)*height d r) h2
  linarith only [ha,hb,h4]

def zeroCost (M N d r : ℕ) :=
  6*N^2/(d:ℝ) * (scale M d r ^ 2 * (lim r * (2*Z M N d (lim r))))

def highCost (N d r : ℕ) :=
  cap N d r ^ 2 * ((d.divisors.card:ℝ)*√d) * (48*(lim r:ℝ)^3*height d r^2)

def nonzeroCost (M N d r : ℕ) :=
  6*N^2/(d:ℝ) * (scale M d r ^ 2 * (lim r * (lim r * highCost N d r)))

theorem divide_cost (hd : 0 < d) (hr : 0 < r) (hn : d ≤ N) (M : ℕ) :
    6*N^2/(d:ℝ) * upper M N d r ≤ zeroCost M N d r + nonzeroCost M N d r := by
  have h : Y N d (lim r) ≤ highCost N d r := by
    unfold Y factor highCost height
    have := bill_nn hd (2*N) (lim r)
    have hh := bill_le hd hr hn
    gcongr
  unfold upper zeroCost nonzeroCost
  simp only [mul_add]
  gcongr

theorem pay_zero (hd : 0 < d) (hr : 0 < r) (hm : 0 < M) (N : ℕ) :
    zeroCost M N d r = 18432 * base M N d ^ 4 * (d/(M:ℝ)) * height d r := by
  unfold zeroCost scale Z base height lim
  push_cast;field_simp;ring

theorem pay_high (hd : 0 < d) (hr : 0 < r) (M N : ℕ) :
    nonzeroCost M N d r = 382205952 * base M N d ^ 4 *
      ((d.divisors.card:ℝ)*r^10/√d) * height d r ^ 4 := by
  unfold nonzeroCost highCost scale cap base lim
  push_cast
  rw [show (d.divisors.card:ℝ)*r^10/√d =
      (d.divisors.card:ℝ)*r^10*√d/d by
        rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc _ (√d),Real.mul_self_sqrt (by positivity)]]
  field_simp;ring

end MX74
