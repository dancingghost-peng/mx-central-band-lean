import Laplace37
import Balance37
import Expansion37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


open scoped Classical
variable {l : ℝ} {f : ℂ → ℝ}

theorem PDE37.ball (h : PDE37 l f) (z : ℍ) :
    Sol37 l (2*π*onH37 f z) (B37 (onH37 f) z) :=
  solution37 h.classical.cont (fun _ hs => balance37 h.classical z hs)

def Live37 (l : ℝ) := ∃ f, PDE37 l f ∧ ∃ z : ℍ, onH37 f z ≠ 0
def model37 {l : ℝ} (e : Live37 l) := e.choose
def origin37 {l : ℝ} (e : Live37 l) := e.choose_spec.2.choose
theorem live37data (e : Live37 l) :
    PDE37 l (model37 e) ∧ onH37 (model37 e) (origin37 e) ≠ 0 :=
  ⟨e.choose_spec.1,e.choose_spec.2.choose_spec⟩

def sigma37 (l t : ℝ) : ℝ :=
  if e : Live37 l then B37 (onH37 (model37 e)) (origin37 e) (cosh t-1) /
    onH37 (model37 e) (origin37 e) else 0

theorem PDE37.mean (h : PDE37 l f) (e : Live37 l) (hl : 0 < l)
    {t : ℝ} (ht : 0 < t) (z : ℍ) :
    (∫ w in Metric.ball z t, onH37 f w) = sigma37 l t * onH37 f z := by
  have v : 0 < cosh t - 1 := sub_pos.mpr (one_lt_cosh.mpr ht.ne')
  have b : ball37 z (cosh t-1) = Metric.ball z t := by
    rw [ball37eq z v,r37,show 1+(cosh t-1) = cosh t by ring,arcosh_cosh ht.le]
  rw [← b,sigma37,dif_pos e]
  obtain ⟨u,w⟩ := live37data e
  have y := (h.ball z).compare hl (u.ball (origin37 e)) _ v
  change B37 (onH37 f) z (cosh t-1) = _
  rw [div_mul_eq_mul_div,eq_div_iff w]
  apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
  linear_combination y

theorem sigma37limit (e : Live37 l) :
    Tendsto (fun t => (sigma37 l t - π*t^2)/t^4) (𝓝[>] 0)
      (𝓝 (π*(1/12-l/8))) := by
  obtain ⟨a,v⟩ := live37data e
  let b := onH37 (model37 e) (origin37 e)
  have u : b ≠ 0 := v
  have r := (a.ball (origin37 e)).fourth
  unfold ratio37 at r
  have q := r.div_const b
  have g : ((2*π*b)/24-l*(2*π*b)/16)/b = π*(1/12-l/8) := by field_simp;ring
  rw [g] at q
  apply q.congr'
  filter_upwards with t
  rw [sigma37,dif_pos e]
  change (_ - 2*π*b*t^2/2)/t^4/b = (_ / b - π*t^2)/t^4
  simp only [div_eq_mul_inv]
  field_simp

theorem separated37 {r : ℝ} (u : Live37 l) (v : Live37 r) (ne : l ≠ r) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ sigma37 l t ≠ sigma37 r t := by
  by_contra h
  have t : (fun x => (sigma37 l x - π*x^2)/x^4) =ᶠ[𝓝[>] 0]
      (fun x => (sigma37 r x - π*x^2)/x^4) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
    have a : sigma37 l x = sigma37 r x := by
      by_contra b
      exact h ⟨x,hx.1,hx.2,b⟩
    rw [a]
  have q := tendsto_nhds_unique ((sigma37limit u).congr' t) (sigma37limit v)
  have b := mul_left_cancel₀ Real.pi_ne_zero q
  exact ne (by linarith)

end Spec
end Estimate
end MX19
