import Interp29
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

theorem box_tile {z : ℂ} (hz : z ∈ box29) : ∃ n : ℕ, n < 15 ∧ z ∈ tile29 n := by
  obtain ⟨a,b⟩ := hz
  by_cases e : z.re = 31/2
  · exact ⟨14,by decide,by norm_num [tile29,e]⟩
  let n := ⌊z.re-1/2⌋₊
  have h₀ : (n:ℝ) ≤ z.re-1/2 := Nat.floor_le (by linarith)
  have h₁ : z.re-1/2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have h₂ : (n:ℝ) < 15 := by linarith [lt_of_le_of_ne b e]
  exact ⟨n,by exact_mod_cast h₂,by constructor <;> linarith⟩

theorem box_slow : Slow Complex.im box29 (fun z => (Complex.Gamma z)⁻¹) := by
  apply slow_recip 1 (M:=31/2) (A:=31/2) (B:=1) (f:=id)
  · intro z hz
    obtain ⟨a,b⟩ := hz
    simp only [id_eq,Nat.cast_one]
    exact ⟨by linarith,b⟩
  · intro z hz
    obtain ⟨a,b⟩ := hz
    apply (Complex.norm_le_abs_re_add_abs_im z).trans
    rw [abs_of_nonneg (by linarith : 0 ≤ z.re),one_mul]
    exact add_le_add b le_rfl

theorem box_price {z : ℂ} (hz : z ∈ box29) :
    ‖Complex.Gamma z‖ ≤ G29*Real.exp (level29 z.re z.im) ∧
    ‖(Complex.Gamma z)⁻¹‖ ≤ G29*Real.exp (-level29 z.re z.im) := by
  obtain ⟨n,hn,he⟩ := box_tile hz
  have hg : Slow Complex.im box29 Complex.Gamma :=
    slow_gamma (by norm_num : (0:ℝ)<1/2) (b:=31/2) (f:=id) fun _ e => e
  constructor
  · have h : ∀ w ∈ box29, DifferentiableAt ℂ Complex.Gamma w :=
      fun w hw => gamma_diff (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hw.1)
    simpa only [one_mul] using interpolate29 (by norm_num : |(1:ℝ)|=1) h hg
      (fun m hm w e => by simpa only [one_mul] using (grid_uniform m hm w e).1) hn he
  · have h : ∀ w ∈ box29, DifferentiableAt ℂ (fun v => (Complex.Gamma v)⁻¹) w :=
      fun w _ => Complex.differentiable_one_div_Gamma w
    simpa only [neg_one_mul] using interpolate29 (by norm_num : |(-1:ℝ)|=1) h box_slow
      (fun m hm w e => by simpa only [neg_one_mul] using (grid_uniform m hm w e).2) hn he

end Spec

end Estimate
end MX19
