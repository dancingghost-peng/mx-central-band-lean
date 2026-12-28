import Submean91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {z : ℍ} {s l : ℝ} {f : ℍ → ℝ}

def avg (f : ℍ → ℝ) (z : ℍ) (s : ℝ) := B37 f z s / (2*π*s)

theorem variance (c : Continuous f) (z : ℍ) (e : 0<s) :
    (∫ w in ball37 z s, (f w - avg f z s)^2) =
      B37 (fun w => (f w)^2) z s - (2*π*s)*(avg f z s)^2 := by
  have h (w : ℍ) : (f w - avg f z s)^2 =
      ((f w)^2 - 2*avg f z s*f w) + (avg f z s)^2 * 1 := by ring
  simp_rw [h]
  have i : IntegrableOn (fun w => (f w)^2) (ball37 z s) := ball37int (c.pow 2) z e
  have j := (ball37int c z e).const_mul (2*avg f z s)
  have y := (ball37int (show Continuous (fun _ : ℍ => (1:ℝ)) from continuous_const) z e).const_mul ((avg f z s)^2)
  have k : IntegrableOn (fun w => (f w)^2 - 2*avg f z s*f w) (ball37 z s) := i.sub j
  rw [integral_add k y]
  rw [integral_sub i j,integral_const_mul,integral_const_mul]
  change B37 (fun w => (f w)^2) z s - 2*avg f z s*B37 f z s +
    (avg f z s)^2 * B37 (fun _ => 1) z s = _
  rw [area z e]
  unfold avg
  field_simp
  ring

theorem split_bound (c : Continuous f) (e : 0<s) (b : l≤0)
    (u : Sol37 l (2*π*f z) (B37 f z)) :
    (2*π*s)*(f z)^2 ≤ (2*π*s)*(avg f z s)^2 ∧
    (2*π*s)*(avg f z s)^2 ≤ B37 (fun w => (f w)^2) z s := by
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := submean u b e
    unfold avg
    rw [show B37 f z s / (2*π*s) = (B37 f z s/s)/(2*π) by field_simp,div_pow,
      le_div_iff₀ (by positivity),mul_comm]
    rwa [mul_pow] at h
  rw [← sub_nonneg,←variance c z e]
  exact integral_nonneg (fun _ => sq_nonneg _)

theorem equality (c : Continuous f) (e : 0<s) (b : l≤0)
    (u : Sol37 l (2*π*f z) (B37 f z))
    (h : B37 (fun w => (f w)^2) z s = (2*π*s)*(f z)^2) :
    ∀ w ∈ ball37 z s, f w = f z := by
  have i := split_bound c e b u
  have j : (∫ w in ball37 z s, (f w-avg f z s)^2) = 0 := by
    rw [variance c z e,sub_eq_zero]
    exact le_antisymm (h.le.trans i.1) i.2
  have k := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (ball37int ((c.sub continuous_const).pow 2) z e)).mp j
  have t : f =ᵐ[volume.restrict (ball37 z s)] fun _ => avg f z s := by
    filter_upwards [k] with w hw
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hw)
  let _ := open36
  have q := Measure.eqOn_open_of_ae_eq t (isOpen_lt (u37cont z) continuous_const)
    c.continuousOn continuousOn_const
  have hz : z ∈ ball37 z s := by simpa [ball37,u37] using e
  exact fun _ hw => (q hw).trans (q hz).symm
end MX91
