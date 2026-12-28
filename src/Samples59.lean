import Coordinates59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

open MX49
variable {r V A n : ℤ} {C : ℕ}

/-- Recover the actual normalized first Poisson weights and the two original
root phases, including entries at which one smooth weight vanishes. -/
theorem real_record (x y : Side r V A C n) (Q M : MX48.Scale)
    (K N j l k : ℝ) (hK : 0 < K) (hQ : 4 ≤ Q.n)
    (hx : (x.m:ℝ) = k*j) (hy : (y.m:ℝ) = k*l)
    (he : 0 < (y.c:ℝ)) (hr : r ≠ 0) :
    let p := axes K j l N Q.n r x.c y.c M.n x.h y.h ((A:ℝ)*V)
    let w := (one.bump ((n:ℝ)/N):ℂ) * ((((Q.n:ℝ)/M.n)^2:ℝ) *
      (fQ Q M x.h x.q * star (fQ Q M y.h y.q)))
    record r V A n C (x.num-y.num) (w*(𝐞 (x.angle-y.angle):ℂ))
      ((p.test (k/K)).f (x.q/(Q.n:ℝ))) := by
  intro p w
  have hz : (r:ℝ) ≠ 0 := by exact_mod_cast hr
  have hq : 0 < (Q.n:ℝ) := by exact_mod_cast Q.pos
  have h₁ : (n:ℝ) = k*j+r*x.c*x.q := by rw [←hx];exact_mod_cast x.row
  have h₂ : (n:ℝ) = k*l+r*y.c*y.q := by rw [←hy];exact_mod_cast y.row
  have ha : (y.q:ℝ)/Q.n=(x.c:ℝ)/y.c*(x.q/(Q.n:ℝ))+k*(j-l)/(r*y.c*(Q.n:ℝ)) := by
    field_simp
    linear_combination h₁-h₂
  refine Or.inr ⟨x,y,w,rfl,rfl,?_⟩
  change p.weight (k/K) (x.q/(Q.n:ℝ)) = _
  unfold p
  rw [axes_value Q M _ _ hQ hK rfl h₁ ha]
  unfold w
  by_cases h : Q.bump (x.q:ℝ) = 0
  · simp [fQ,h]
  by_cases h' : Q.bump (y.q:ℝ) = 0
  · simp [fQ,h']
  have ex := (q_window Q _ h).1
  have ey := (q_window Q _ h').1
  have HH : (4:ℝ) ≤ Q.n := by exact_mod_cast hQ
  rw [inv_exact (by linarith : (1:ℝ) ≤ x.q),inv_exact (by linarith : (1:ℝ) ≤ y.q)]
  have hph : (x.h:ℝ)*(A*V:ℝ)*(x.q:ℝ)⁻¹/(k*j)-(y.h:ℝ)*(A*V:ℝ)*(y.q:ℝ)⁻¹/(k*l) =
      x.realPart-y.realPart := by
    rw [Side.realPart,Side.realPart,hx,hy]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [hph,char25]
  ring

theorem shift_size {y x w d : ℝ} (h : 1 ≤ 2*y) (hx : x ∈ Set.Icc (0:ℝ) 5)
    (hw : w ∈ Set.Icc (0:ℝ) 1) (hh : w*x+d*y ∈ Set.Icc (0:ℝ) 5) :
    |d| ≤ 12 := by
  have := mul_le_mul hw.2 hx.2 hx.1 (by norm_num)
  have := mul_nonneg hw.1 hx.1
  rw [abs_le]
  constructor <;> nlinarith [hh.1,hh.2]

end MX59
