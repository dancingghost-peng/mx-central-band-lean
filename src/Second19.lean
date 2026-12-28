import Poisson19
import Seven19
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

/-- h is a signed integer. The parameter g is k*j₁, and g*v is k*P.
The translation is performed before any absolute value. -/
def signedKl (h n : ℤ) (c : ℕ) :=
  ∑ z ∈ unitsK c, (𝐞 (((h:ℝ)*z+(n:ℝ)*invK c z)/c):ℂ)

theorem second_poisson (p : Test) {g v : ℕ} (hg : 0 < g) (hv : 0 < v)
    (u n : ℤ) :
    (∑ z ∈ unitsK (g*v), (𝐞 ((n:ℝ)*z/((g*v:ℕ):ℝ)):ℂ) *
      ∑' i : ℤ, p.f (invK (g*v) z-g*(u:ℝ) + ((g*v:ℕ):ℝ)*i)) =
    ∑' h : ℤ, ((((g*v:ℕ):ℂ)⁻¹ * 𝓕 p.f (h/((g*v:ℕ):ℝ))) *
      ((𝐞 (-(h:ℝ)*u/v):ℂ) * signedKl n h (g*v))) := by
  rw [finite_modes _ p (show 0 < ((g*v:ℕ):ℝ) by positivity)
    (fun z : ℕ => invK (g*v) z-g*(u:ℝ))
    (fun z => (𝐞 ((n:ℝ)*z/((g*v:ℕ):ℝ)):ℂ))]
  apply tsum_congr
  intro h
  simp only [Complex.ofReal_natCast]
  congr 1
  rw [signedKl,mul_sum]
  apply sum_congr rfl
  intro z _
  have he : (n:ℝ)*z/((g*v:ℕ):ℝ) + h*(invK (g*v) z-g*u)/((g*v:ℕ):ℝ) =
      -(h:ℝ)*u/v + (h*invK (g*v) z+(n:ℝ)*z)/((g*v:ℕ):ℝ) := by
    rw [Nat.cast_mul]; field_simp; ring
  rw [add_comm (h*invK (g*v) z) ((n:ℝ)*z)] at he
  simpa only [AddChar.map_add_eq_mul,Circle.coe_mul] using congrArg (fun x => (𝐞 x:ℂ)) he

theorem coeff_eq (h n : ℤ) (l m c : ℕ) (s : ℤ) (hh : h = s*l) (hn : n = m) :
    signedKl h n c = klSigned s l m c := by
  subst h n
  simp [signedKl,klSigned]
end MX19
