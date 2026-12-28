import Smooth23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

open scoped SchwartzMap RealInnerProductSpace
abbrev Sheet := ℕ → 𝓢(Plane,ℂ)
def physical (D : Finset ℕ) (F : Sheet) (m : ℕ) :=
  1 + (insert 0 D).sup' (insert_nonempty _ _) (fun d => max 0 (sobCost (F d) m))
def allowance (M : ℝ) (m : ℕ) (w : Plane) := M / (1+‖w‖)^(m+3)
def unitCol (F : Sheet) (M : ℝ) (m : ℕ) (w : Plane) (d : ℕ) :=
  𝓕 (F d) w / (allowance M m w:ℂ)

theorem physical_ge (D : Finset ℕ) (F : Sheet) (m : ℕ) :
    0 < physical D F m ∧ ∀ d ∈ D, sobCost (F d) m ≤ physical D F m := by
  unfold physical
  let a := fun d => max 0 (sobCost (F d) m)
  have hu := le_sup' a (mem_insert_self 0 D)
  have hz : 0 ≤ a 0 := le_max_left _ _
  refine ⟨by change 0 < 1 + (insert 0 D).sup' (insert_nonempty _ _) a; linarith,?_⟩
  intro d hd
  have he : sobCost (F d) m ≤ (insert 0 D).sup' (insert_nonempty _ _) a :=
    (le_max_right _ _).trans (le_sup' a (mem_insert_of_mem hd))
  exact he.trans (le_add_of_nonneg_left (by norm_num))

theorem norm_col (D : Finset ℕ) (F : Sheet) (m : ℕ) (w : Plane)
    (d : ℕ) (hd : d ∈ D) :
    ‖unitCol F (physical D F (m+3)) m w d‖ ≤ 1 := by
  have hp := physical_ge D F (m+3)
  have h := hp.1
  rw [unitCol,norm_div,Complex.norm_real,Real.norm_eq_abs,allowance,abs_of_pos (by positivity),
    div_le_iff₀ (by positivity),one_mul,le_div_iff₀ (by positivity),mul_comm]
  exact (smooth_decay (F d) _ w).trans (hp.2 _ hd)

theorem allow_cancel (F : Sheet) {M : ℝ} (h : 0 < M) (m : ℕ) (w : Plane) (d : ℕ) :
    (allowance M m w:ℂ)*unitCol F M m w d = 𝓕 (F d) w := by
  have h₁ : 0 < allowance M m w := by unfold allowance; positivity
  rw [unitCol,mul_div_cancel₀ _ (by exact_mod_cast h₁.ne')]

theorem param_mass (M : ℝ) (m : ℕ) :
    Integrable (fun w : Plane => allowance M m w*(1+‖w‖)^m) ∧
    (∫ w : Plane, allowance M m w*(1+‖w‖)^m) = M*(∫ w : Plane, snow w) := by
  have he : (fun w : Plane => allowance M m w*(1+‖w‖)^m) = fun w => M*snow w := by
    funext w
    rw [allowance,pow_add,snow]
    field_simp
  rw [he,integral_const_mul]
  exact ⟨snow_int.const_mul M,rfl⟩

theorem osc_norm (a x : ℝ) : ‖osc23 a x‖ = 1 := Circle.norm_coe _

theorem plane_int (f : 𝓢(Plane,ℂ)) (x y : ℝ) :
    Integrable (fun w : Plane => 𝓕 f w * osc23 (w 0) x * osc23 (w 1) y) := by
  have hi : Integrable (fun w : Plane => 𝓕 f w) := (𝓕 f).integrable
  refine hi.mono ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hc : Continuous (fun w : Plane => 𝓕 f w) := (𝓕 f).continuous
    have ho (i : Fin 2) (t : ℝ) : Continuous (fun w : Plane => osc23 (w i) t) := by
      simp only [osc23,fourierChar_apply]
      fun_prop
    exact (hc.mul (ho 0 x)).mul (ho 1 y)
  · filter_upwards with w
    simp only [norm_mul,osc_norm,mul_one,le_refl]

def modulate (p : Test) (a : ℝ) : Test where
  f x := p.f x * osc23 a x
  sm := by
    have hp := p.sm
    have hc : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    simp only [osc23,fourierChar_apply]
    fun_prop
  cp := p.cp.mul_right (f':=fun x => osc23 a x)

def rightTwist (w : ℕ → ℂ) (a : ℝ) (l : ℕ) :=
  w l * star (osc23 a (Real.log l))

theorem right_axis (p : Test) {Y : ℝ} (hy : 0 < Y) (r : ℕ) (a : ℤ) (t : ℝ) :
    rightTwist (axisWeight p Y r a) t = axisWeight (pshift p Y (2*t)) Y r a := by
  rw [← twist_axis p hy]
  funext l
  simp only [rightTwist,twistR,chi,osc23,show 2*t*(Real.log l/2)=t*Real.log l by ring]
end MX19
