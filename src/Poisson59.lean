import Projected58
import Progressions23
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {k P V B A : ℕ} {r b u : ℤ} {Y : ℝ}

theorem transform_line (p : Test) {A : ℝ} (hp : 0 < A) (b h : ℝ) :
    𝓕 (line p A b) h = ((A:ℂ)⁻¹ * 𝓕 p.f (h/A)) * (𝐞 (h*b/A):ℂ) := by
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
  simp only [Real.fourier_real_eq,Circle.smul_def,smul_eq_mul]
  change _ = ((A:ℂ)⁻¹ * ∫ x, f x) * _
  rw [hz,← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  have hh : -(x*(h:ℝ)) = -((b+A*x)*(h/A)) + h*b/A := by field_simp; ring
  simp only [f,g,MX19.line,abs_of_pos hp,Complex.real_smul]
  rw [hh,AddChar.map_add_eq_mul,Circle.coe_mul]
  have hA : (A:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp


def pulled (p : Test) (shift : ℝ) (hy : 0 < Y) : Test :=
  ⟨line p Y⁻¹ (shift/Y), (nice_line p (inv_pos.mpr hy) _).1, (nice_line p (inv_pos.mpr hy) _).2⟩

def move (P : ℕ) (σ : ℝ) (u h : ℤ) := (𝐞 ((h:ℝ)/P*(σ-u)):ℂ)
def freq (p : Test) (Y σ : ℝ) (k P : ℕ) (u m h : ℤ) :=
  ((Y:ℂ)*𝓕 p.f (Y*h/((k*P:ℕ):ℝ))) *
   (move P σ u h * (signedKl m h (k*P) / ((k*P:ℕ):ℂ)))

theorem dual_eq (p : Test) (hy : 0 < Y) (hk : 0 < k) (hp : 0 < P)
    (σ : ℝ) (m h : ℤ) :
    dual23 (pulled p (k*σ) hy) k P u m h = freq p Y σ k P u m h := by
  unfold dual23 freq move
  change ((((k*P:ℕ):ℂ)⁻¹ * 𝓕 (line p Y⁻¹ (k*σ/Y)) (h/((k*P:ℕ):ℝ))) * _) = _
  rw [transform_line _ (inv_pos.mpr hy)]
  have he : ((h:ℝ)/((k*P:ℕ):ℝ))*(k*σ/Y)/Y⁻¹ + -(h:ℝ)*u/P =
      (h:ℝ)/P*(σ-u) := by rw [Nat.cast_mul];field_simp;ring
  rw [←he,AddChar.map_add_eq_mul,Circle.coe_mul,
    show ((h:ℝ)/((k*P:ℕ):ℝ))/Y⁻¹=Y*h/((k*P:ℕ):ℝ) by rw [div_inv_eq_mul];ring,
    Complex.ofReal_inv,inv_inv]
  ring

theorem shifted_poisson (p : Test) (hy : 0 < Y) (hk : 0 < k) (hp : 0 < P)
    (σ : ℝ) (m : ℤ) (S : Finset ℤ)
    (out : ∀ t : ℤ, t ∉ S → p.f ((t+k*σ)/Y) = 0)
    (F : ℤ → ℂ) (H : ∀ t ∈ S, ∀ z ∈ unitsK (k*P),
      ((k*P:ℕ):ℤ) ∣ (t+k*u)*z-1 →
      F t = (𝐞 ((m:ℝ)*z/((k*P:ℕ):ℝ)):ℂ)*p.f ((t+k*σ)/Y)) :
    (∑ t ∈ S, if IsCoprime (t+k*u) ((k*P:ℕ):ℤ) then F t else 0) =
      ∑' h : ℤ, freq p Y σ k P u m h := by
  have he (t : ℤ) : (pulled p (k*σ) hy).f t = p.f ((t+k*σ)/Y) := by
    change p.f (k*σ/Y+Y⁻¹*t) = _
    congr 1;ring
  rw [poisson_units (pulled p (k*σ) hy) S hk hp u m (fun i hi => by rw [he,out i hi])
    F (fun t ht z hz hc => by rw [he,H t ht z hz hc])]
  exact tsum_congr (fun h => dual_eq p hy hk hp σ m h)

end MX59
