import DoublePS
import Absolute
open MeasureTheory Real FourierTransform
open scoped FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Finset
/-- p(u)=exp(u)V(exp u). The values below use V itself. -/
def Test.read (p : Test) (x : ℝ) : ℂ :=
  if 0 < x then (x:ℂ)⁻¹ * p.f (Real.log x) else 0

def Test.sample (p : Test) (Y α x : ℝ) : ℂ :=
  (𝐞 (α*x):ℂ) * p.read (x/Y)

theorem axis (p : Test) {Y : ℝ} (hy : 0 < Y) (α n : ℝ) (g : ℝ → ℂ) :
    𝓕 (fun x => p.sample Y α x * g (Real.log (x/Y))) n =
    (Y:ℂ) * ∫ u, (p.twist (Y*(α-n))).f u * g u := by
  rw [Real.fourier_real_eq]
  have h0 (x : ℝ) (hx : x ≤ 0) :
      (𝐞 (-(x*n))) • (p.sample Y α x * g (Real.log (x/Y))) = (0:ℂ) := by
    simp [Test.sample,Test.read, not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hx hy.le)]
  rw [log_subst _ hy h0,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have hh : Y*Real.exp u/Y = Real.exp u := by field_simp
  have he : ((Real.exp u):ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos u).ne'
  simp only [Circle.smul_def,smul_eq_mul,Test.sample,Test.read,hh,if_pos (Real.exp_pos u),
    Real.log_exp,Test.twist,Complex.ofReal_mul]
  rw [show Y*(α-n)*Real.exp u = -(Y*Real.exp u*n) + α*(Y*Real.exp u) by ring,
    AddChar.map_add_eq_mul,Circle.coe_mul]
  field_simp

/-- Raw lattice samples, including the physical factor 1/c. -/
def tile (K : ℝ → ℂ) (p q : Test) (Y z α β : ℝ) (c : ℕ) (x y : ℝ) : ℂ :=
  q.sample Y β y * (K (z+Real.log (x/Y)+Real.log (y/Y)) * (p.sample Y α x / c))

theorem transform_tile (K : ℝ → ℂ) (p q : Test) {Y : ℝ} (hy : 0 < Y)
    (z α β : ℝ) (c : ℕ) (n m : ℤ) :
    𝓕 (partialY (tile K p q Y z α β c) n) (m:ℝ) =
      ((Y^2/c:ℝ):ℂ) * integral2 K p q z (Y*(α-m)) (Y*(β-n)) := by
  let w := q.twist (Y*(β-n))
  let g := fun u => (Y:ℂ)/c * ∫ v, K (z+u+v)*w.f v
  have hh : partialY (tile K p q Y z α β c) n =
      fun x => p.sample Y α x * g (Real.log (x/Y)) := by
    funext x
    unfold partialY tile
    rw [axis q hy β n (fun v => K (z+Real.log (x/Y)+v)*(p.sample Y α x/c))]
    change (Y:ℂ) * (∫ v, w.f v * (K (z+Real.log (x/Y)+v)*(p.sample Y α x/c))) = _
    unfold g
    simp only [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    ring
  rw [hh,axis p hy α m g]
  unfold g integral2 w
  push_cast
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  apply integral_congr_ae
  filter_upwards with v
  ring
end MX18
