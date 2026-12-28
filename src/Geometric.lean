import Opened
import Kernel
open MeasureTheory Real FourierTransform
open scoped FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Finset

/-- The actual entry S(m,n;c)/c split into individual units.
K(v) here means the BK function evaluated at exp(v/2). -/
def geometric (K : ℝ → ℂ) (m n : ℕ) {level : ℕ} (u : UnitIndex level) : ℂ :=
  (𝐞 (m*(u.z:ℝ)/u.c) : ℂ) * (𝐞 (n*(u.inv:ℝ)/u.c) : ℂ) *
  K (Real.log m + Real.log n - 2*Real.log u.c) / u.c

def axisWeight (p : Test) (Y : ℝ) (r : ℕ) (a : ℤ) (l : ℕ) :=
  p.sample Y (a/(r:ℝ)) l

theorem opposite (x : ℝ) : (𝐞 (-x) : ℂ) = star (𝐞 x : ℂ) := by
  rw [AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj,Complex.star_def]

variable {level : ℕ}
theorem UnitIndex.alpha_split (u : UnitIndex level) (b : Scale) (d : ℕ) (a : ℤ) (l : ℕ) :
    u.alpha b.r d a * l = ((d*l:ℕ):ℝ)*u.z/u.c + (a/(b.r:ℝ))*l := by
  have hc := u.hc
  have hr := b.hr
  unfold alpha U
  push_cast
  field_simp

theorem UnitIndex.beta_split (u : UnitIndex level) (b : Scale) (e : ℕ) (a : ℤ) (l : ℕ) :
    u.beta b.r e a * l = ((e*l:ℕ):ℝ)*u.inv/u.c + -((a/(b.r:ℝ))*l) := by
  have hc := u.hc
  have hr := b.hr
  unfold beta V
  push_cast
  field_simp
  ring

def scaleMatches (b : Scale) (d e : ℕ) :=
  2*Real.log b.R = 2*Real.log b.Y + Real.log d + Real.log e

theorem opened_eq (K : ℝ → ℂ) (p q : Test) (b : Scale) {d e : ℕ} (a : ℤ)
    (hq : ∀ x, q.read x = star (p.read x)) (hb : scaleMatches b d e)
    (hd : 0 < d) (he : 0 < e) (u : UnitIndex level) (l k : ℕ) :
    b.opened K p q d e a u l k =
    (axisWeight p b.Y b.r a l * star (axisWeight p b.Y b.r a k)) *
      geometric K (d*l) (e*k) u := by
  have hc := u.hc
  have hR := b.hR
  have hy := b.hy
  by_cases hl : l = 0
  · simp [hl,Scale.opened,tile,axisWeight,Test.sample,Test.read]
  by_cases hk : k = 0
  · simp [hk,Scale.opened,tile,axisWeight,Test.sample,Test.read]
  have hz : 2*Real.log (b.R/u.c) + Real.log ((l:ℝ)/b.Y) + Real.log ((k:ℝ)/b.Y) =
      Real.log ((d*l:ℕ):ℝ) + Real.log ((e*k:ℕ):ℝ) - 2*Real.log u.c := by
    push_cast
    rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    unfold scaleMatches at hb
    linarith
  unfold Scale.opened tile axisWeight Test.sample geometric
  rw [hz,u.alpha_split,u.beta_split,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,
    Circle.coe_mul,Circle.coe_mul,opposite,hq,star_mul]
  ring
end MX18
