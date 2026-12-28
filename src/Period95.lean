import Cusp95
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX95
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n} {l y : ℝ} {f : ℍ → ℂ}
open MX90

theorem returns (u : Autom33 n false 0 f) (a : G33) {w : ℕ} (r : a*shiftMat38 w*a⁻¹ ∈ Gamma0 n) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (line38 (Slash33 false 0 a f) hy) w := by
  intro x
  have j := congrFun (translateEq38 u r) (point38 x hy)
  rw [slashprod33] at j
  have e : hd33 (shiftMat38 w) (point38 x hy) = 1 := by
    change ((0:ℤ):ℂ)*_+((1:ℤ):ℂ) = 1
    simp
  have z : shiftMat38 w • point38 x hy = point38 (x+w) hy := by
    apply UpperHalfPlane.ext
    rw [sl33,e]
    change (((1:ℤ):ℂ)*_ + ((w:ℤ):ℂ))/1 = _
    apply Complex.ext <;> simp [point38]
  rw [Slash33,z,e,show phase33 false 0 1 = 1 by simp [phase33],star_one,one_mul] at j
  exact j

/-- Mean in coordinates x+iY ↦ a(w x+i wY), allowing any returning period. -/
def CuspMean (n : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ a : G33, ∃ w : ℕ, 0 < (w:ℝ) ∧ a*shiftMat38 w*a⁻¹ ∈ Gamma0 n ∧
    ∀ {Y : ℝ} (_p : 0 < Y) (r : 0 < (w:ℝ)*Y),
      (∫ x in (0:ℝ)..1, line38 (Slash33 false 0 a f) r ((w:ℝ)*x + 0)) = 0

theorem recover (u : Autom33 n false 0 f) (c : Continuous f) (m : CuspMean n f) :
    ZeroModes n f := by
  intro a y hy
  obtain ⟨w,p,h,j⟩ := m a
  have k : (w:ℝ)*(y/w) = y := mul_div_cancel₀ _ p.ne'
  have v := j (div_pos hy p) (by rw [k];exact hy)
  simp only [k] at v
  rw [intervalIntegral.integral_comp_mul_add _ p.ne',mul_zero,mul_one,zero_add] at v
  have e := (smul_eq_zero.mp v).resolve_left (inv_ne_zero p.ne')
  have b := lineCont38 (contSlash38 c false 0 a) hy
  have i := boundMode38 b (returns u a h hy) p.ne' 0 (by simpa using e)
  simpa using noMode38 b (atCusp38 u a hy) i 0

theorem null (sf : Squarefree n) (a : Autom33 n false 0 f)
    (c : Continuous f) (m : MemLp f 2 (area43 n))
    (h : (∫ z, ‖f z‖^2 ∂area43 n) = 0) : f = 0 := by
  have j : Integrable (fun z => ‖f z‖^2) (area43 n) := m.integrable_norm_pow (by decide)
  have d := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) j).mp h
  apply MX91.unique_ae sf a (by intro g _ z; exact (mul_zero _).symm) c continuous_const
  filter_upwards [d] with z hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
end MX95
