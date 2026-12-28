import End39
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}
open scoped NNReal
variable {l t a b x y : ℝ} {u v w : ℝ → ℂ}

def Small40 (u : ℝ → ℂ) := ∀ B ε : ℝ, 0 < ε → ∃ t, B < t ∧ ‖u t‖ < ε

theorem Small40.coeff (h : Small40 u) (c : ℂ) : Small40 (fun t => c * u t) := by
  intro B ε he
  obtain ⟨s,w,g⟩ := h B (ε/(‖c‖+1)) (by positivity)
  refine ⟨s,w,?_⟩
  rw [norm_mul]
  nlinarith [(lt_div_iff₀ (by positivity : 0 < ‖c‖+1)).mp g,norm_nonneg (u s)]

theorem Small40.mix (hu : Tendsto u atTop (𝓝 0)) (hv : Small40 v) (a b : ℂ) :
    Small40 (fun s => a * u s - b * v s) := by
  intro B ε he
  have e : Tendsto (fun s => ‖a*u s‖) atTop (𝓝 0) := by simpa using (hu.const_mul a).norm
  obtain ⟨T,w⟩ := eventually_atTop.1 (e.eventually (gt_mem_nhds (half_pos he)))
  obtain ⟨r,g,p⟩ := hv.coeff b (max B T) _ (half_pos he)
  exact ⟨r,(le_max_left B T).trans_lt g,
    (norm_sub_le _ _).trans_lt (by linarith [w r ((le_max_right B T).trans g.le)])⟩

theorem smallK40 (ν : ℝ) (k : ℕ) (bound : -(7/64)^2 ≤ ν) :
    Small40 (shape31 false k ν) := by
  let z := Complex.I*order ν
  have hb := abs_le.mp (imaginary (ν:=ν) bound)
  have h1 : 0 < (((2:ℂ)+z)/2).re := by simp [z];linarith [hb.2]
  have h2 : 0 < (((2:ℂ)-z)/2).re := by simp [z];linarith [hb.1]
  intro B ε he
  by_contra! bad
  let T := max B 2
  have hT : 2 ≤ T := le_max_right _ _
  have b := (k_mell h1 h2).1.mono_set (Ioi_subset_Ioi (by linarith : 0 ≤ T))
  have j : IntegrableOn (fun _ => ε) (Ioi T) := by
    apply b.norm.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have tr : T < r := hr
    have hr' : 0 < r := by linarith
    have e := bad (2*r) (by linarith [show B ≤ T from le_max_left _ _])
    rw [shape31,if_neg (by decide),mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at e
    rw [Real.norm_eq_abs,abs_of_pos he]
    apply e.trans
    have eq : densityM (KK z) 2 r = (r:ℂ)*KK z r := by
      rw [densityM,two_mul,Complex.exp_add,← Complex.ofReal_exp,Real.exp_log hr']
      have nz := Complex.ofReal_ne_zero.mpr hr'.ne'
      field_simp
    rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr']
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hr'.le,by nlinarith⟩) (norm_nonneg _)
  simp [integrableOn_const_iff,he.ne'] at j

end Spec
end Estimate
end MX19
