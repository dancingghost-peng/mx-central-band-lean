import Mother49
import Recover48
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Real MeasureTheory FourierTransform MX19.Estimate
open scoped FourierTransform SchwartzMap

def g : 𝓢(ℝ,ℂ) := 𝓕 one.test.sch
def gc : 𝓢(ℝ,ℂ) := g.postcompCLM Complex.conjCLE.toContinuousLinearMap
theorem scaling (s : MX48.Scale) (x : ℝ) :
    𝓕 s.test.f x = (s.n:ℂ)*g (s.n*x) := by
  change 𝓕 s.test.f x = (s.n:ℂ)*𝓕 one.test.f (s.n*x)
  rw [Real.fourier_real_eq,Real.fourier_real_eq]
  have hs : (0:ℝ) < s.n := by exact_mod_cast s.pos
  have ht := Measure.integral_comp_div (fun y : ℝ => 𝐞 (-(y*(s.n*x))) • one.test.f y) s.n
  rw [abs_of_pos hs,Complex.real_smul,Complex.ofReal_natCast] at ht
  refine Eq.trans ?_ ht
  apply integral_congr_ae
  filter_upwards with y
  rw [show y/s.n*(s.n*x) = y*x by field_simp]
  change _ • ((s.bump y):ℂ) = _
  rw [scale_bump]
  rfl
def ρ (t : ℝ) := 2*recip (2*t)
theorem ρ_smooth : ContDiff ℝ ∞ ρ :=
  contDiff_const.mul (smooth_recip.comp (contDiff_const.mul contDiff_id))
theorem inv_exact {t : ℝ} (ht : 1 ≤ t) : recip t = t⁻¹ := by
  have hu : 0 < t := by linarith
  have h : bumper t = 0 := bumper.zero_of_le_dist (by
    rw [Real.dist_eq,sub_zero,abs_of_pos hu]; exact ht)
  rw [recip,h,add_zero]
  field_simp
theorem q_window (s : MX48.Scale) (y : ℝ) (hy : s.bump y ≠ 0) :
    (s.n:ℝ) < 2*y ∧ y ≤ 5*s.n := by
  constructor
  · by_contra! he; exact hy (s.vanishes y (.inl he))
  · by_contra! he; exact hy (s.vanishes y (.inr he))
theorem q_scale (s : MX48.Scale) (hs : 4 ≤ s.n) (y : ℝ) (hy : s.bump y ≠ 0) :
    recip y = ρ (y/s.n) / s.n := by
  have ht : (4:ℝ) ≤ s.n := by exact_mod_cast hs
  have hu : (0:ℝ) < s.n := by linarith
  have hv := (q_window s y hy).1
  have hw : 1 ≤ 2*(y/s.n) := by rw [← mul_div_assoc,le_div_iff₀ hu,one_mul]; exact hv.le
  rw [ρ,inv_exact hw,inv_exact (by linarith)]
  have h : 0 < y := by linarith
  field_simp
def densityQ (x : ℝ) := one.bump x * ρ x
def fQ (s t : MX48.Scale) (i : ℤ) (y : ℝ) :=
  (s.bump y:ℂ)*((recip y:ℂ)*𝓕 t.test.f (i*recip y))
theorem amp_scale (s t : MX48.Scale) (hs : 4 ≤ s.n) (i : ℤ) (y : ℝ) :
    fQ s t i y = ((t.n:ℂ)/s.n)*(densityQ (y/s.n):ℂ)*g (t.n*i/s.n*ρ (y/s.n)) := by
  have hp := s.pos
  unfold fQ densityQ
  by_cases hy : s.bump y = 0
  · rw [← scale_bump,hy]
    simp
  rw [scaling,q_scale s hs y hy,scale_bump,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,
    show (t.n:ℝ)*(i*(ρ (y/s.n)/s.n)) = t.n*i/s.n*ρ (y/s.n) by ring]
  ring

def wave (u w T V t t' : ℝ) :=
  ((densityQ t*densityQ t':ℝ):ℂ)*g (u*ρ t)*gc (w*ρ t')*
    char25 (T*ρ t-V*ρ t')
theorem combine (s t : MX48.Scale) (hs : 4 ≤ s.n) (i i' : ℤ) (y y' B B' X : ℝ) :
    (((s.n:ℝ)/t.n)^2:ℝ) * (fQ s t i y * star (fQ s t i' y')) *
      char25 (i*X*recip y/B-i'*X*recip y'/B') =
    wave (t.n*i/s.n) (t.n*i'/s.n) (i*X/s.n/B) (i'*X/s.n/B') (y/s.n) (y'/s.n) := by
  have hp := s.pos
  have hq := t.pos
  by_cases h : s.bump y = 0
  · simp [fQ,wave,densityQ,← scale_bump,h]
  by_cases h' : s.bump y' = 0
  · simp [fQ,wave,densityQ,← scale_bump,h']
  rw [amp_scale _ _ hs,amp_scale _ _ hs,q_scale s hs y h,q_scale s hs y' h',
    show (i:ℝ)*X*(ρ (y/s.n)/s.n)/B-i'*X*(ρ (y'/s.n)/s.n)/B' =
      i*X/s.n/B*ρ (y/s.n)-i'*X/s.n/B'*ρ (y'/s.n) by ring,wave]
  have hg (x : ℝ) : gc x = star (g x) := rfl
  have sc (w : ℝ) : star (w:ℂ) = w := by simp
  simp only [hg,star_mul,star_div₀,star_natCast,sc,Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_mul]
  have alg (x y A B D E F : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
      (x/y)^2 * (y/x*A*B*(D*(E*(y/x))))*F = A*E*B*D*F := by field_simp
  apply alg
  · exact_mod_cast hp.ne'
  · exact_mod_cast hq.ne'
end MX49
