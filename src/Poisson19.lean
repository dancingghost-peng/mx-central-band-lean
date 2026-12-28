import DoublePS
import Phase
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open MeasureTheory FourierTransform Real
open scoped FourierTransform
variable {q X : ℕ} {D S : Finset ℕ}

def line (p : Test) (A b x : ℝ) := p.f (b+A*x)
def freqTerm (p : Test) (A b : ℝ) (h : ℤ) :=
  ((A:ℂ)⁻¹ * 𝓕 p.f (h/A)) * (𝐞 (h*b/A):ℂ)

theorem nice_line (p : Test) {A : ℝ} (hp : 0 < A) (b : ℝ) : Nice (line p A b) := by
  obtain ⟨s,hc,hs⟩ := exists_compact_iff_hasCompactSupport.mpr p.cp
  refine ⟨p.sm.comp (contDiff_const.add (contDiff_const.mul contDiff_id)),?_⟩
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨(fun y => (y-b)/A) '' s,hc.image (by fun_prop),?_⟩
  intro x hx
  apply hs
  intro hy
  exact hx ⟨_,hy,by dsimp only; field_simp; ring⟩

theorem fourier_line (p : Test) {A : ℝ} (hp : 0 < A) (b : ℝ) (h : ℤ) :
    𝓕 (line p A b) h = freqTerm p A b h := by
  let g := fun x => b + A*x
  have he : g '' Set.univ = Set.univ := by
    ext y
    exact ⟨fun _ => Set.mem_univ _,fun _ => ⟨(y-b)/A,Set.mem_univ _,by unfold g; field_simp; ring⟩⟩
  have hd (x : ℝ) : HasDerivAt g A x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul A).const_add b
  have hi : Set.InjOn g Set.univ :=
    fun _ _ _ _ h => mul_left_cancel₀ hp.ne' (add_left_cancel h)
  let f := fun x : ℝ => (𝐞 (-(x*(h/A))):ℂ) * p.f x
  have hz := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hd x).hasDerivWithinAt) hi f
  rw [he,setIntegral_univ,setIntegral_univ] at hz
  simp only [freqTerm,Real.fourier_real_eq,Circle.smul_def,smul_eq_mul]
  change _ = ((A:ℂ)⁻¹ * ∫ x, f x) * _
  rw [hz,← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  have hh : -(x*(h:ℝ)) = -((b+A*x)*(h/A)) + h*b/A := by field_simp; ring
  simp only [f,g,line,abs_of_pos hp,Complex.real_smul]
  rw [hh,AddChar.map_add_eq_mul,Circle.coe_mul]
  have hA : (A:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

theorem progression (p : Test) {A : ℝ} (hp : 0 < A) (b : ℝ) :
    Summable (freqTerm p A b) ∧
      (∑' z : ℤ, p.f (b+A*z)) = ∑' h : ℤ, freqTerm p A b h := by
  have he : (fun h : ℤ => 𝓕 (line p A b) (h:ℝ)) = freqTerm p A b :=
    funext (fourier_line p hp b)
  rw [← he]
  exact ⟨samples (nice_line p hp b),poisson_one (nice_line p hp b)⟩

/-- A complete finite coefficient, without any assumption on its size. -/
theorem finite_modes {ι : Type} (Z : Finset ι) (p : Test) {A : ℝ} (hp : 0 < A)
    (b : ι → ℝ) (w : ι → ℂ) :
    (∑ z ∈ Z, w z * ∑' n : ℤ, p.f (b z + A*n)) =
    ∑' h : ℤ, ((A:ℂ)⁻¹ * 𝓕 p.f (h/A)) * ∑ z ∈ Z, w z * (𝐞 (h*b z/A):ℂ) := by
  have hs (z : ι) (_ : z ∈ Z) := ((progression p hp (b z)).1).mul_left (w z)
  simp_rw [(progression p hp _).2,← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (f:=fun z h => w z * freqTerm p A (b z) h) hs]
  apply tsum_congr
  intro h
  rw [mul_sum]
  exact sum_congr rfl fun z _ => by rw [freqTerm]; ring
end MX19
