import Basis96
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX96
open ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 44000
variable {n N i x y : ℕ} {sf : Squarefree n} {l : ℝ} {f : ℍ → ℂ} {s : Seeds32} {h : Bool} {sg : ℤ}
attribute [local irreducible] code32 origin32 key32
open MX90


/-- Corollary 4 of Leong, restricted to the tails and reflected by conjugation. -/
def Tail := ∀ t : ℝ, 2 ≤ |t| →
  ‖(riemannZeta (1+Complex.I*t))⁻¹‖ ≤ (29388/1000:ℝ)*Real.log |t|

def reg (z : ℂ) := Function.update (fun w : ℂ => (w-1)*riemannZeta w) 1 1 z

theorem reg_cont : Continuous reg := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases eq_or_ne z 1 with rfl | h
  · unfold reg
    simpa only [continuousAt_update_same] using riemannZeta_residue_one
  apply ContinuousAt.congr_of_eventuallyEq
    ((continuousAt_id.sub continuousAt_const).mul (differentiableAt_riemannZeta h).continuousAt)
  filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds h] with w hw
  exact Function.update_of_ne hw _ _

theorem pole (d : Tail) : LogZeta42 := by
  let v := fun t : ℝ => (1:ℂ)+Complex.I*t
  have vn (t : ℝ) : riemannZeta (v t) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [v])
  have nz (t : ℝ) : reg (v t) ≠ 0 := by
    by_cases h : v t = 1
    · simp [h,reg]
    rw [reg,Function.update_of_ne h]
    exact mul_ne_zero (sub_ne_zero.mpr h) (vn t)
  let W := fun t : ℝ => (v t-1) / reg (v t)
  have u : Continuous v := by unfold v;fun_prop
  have g : Continuous W := (u.sub continuous_const).div (reg_cont.comp u) nz
  obtain ⟨M,p⟩ := (isCompact_Icc (a:=(-2:ℝ)) (b:=2)).exists_bound_of_continuousOn g.continuousOn
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := max (M/Real.log 2) (29388/1000:ℝ)
  have c : 0 ≤ C := le_trans (by norm_num) (le_max_right ..)
  refine ⟨C,c,fun t ht => ?_⟩
  have e : v t ≠ 1 := by simp [v,ht]
  have h : ‖(riemannZeta (v t))⁻¹‖ ≤ C * Real.log (2+|t|) := by
    rcases le_or_gt 2 |t| with a|a
    · exact (d t a).trans (mul_le_mul (le_max_right ..)
        (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith)) c)
    have r : W t = (riemannZeta (v t))⁻¹ := by
      unfold W
      rw [reg,Function.update_of_ne e]
      have k := sub_ne_zero.mpr e
      have y := vn t
      field_simp
    rw [← r]
    exact (p t (abs_le.mp a.le)).trans (((div_le_iff₀ lp).mp
      (show M/Real.log 2 ≤ C from le_max_left ..)).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by simp)) c))
  rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (vn t))] at h
  simpa only [mul_comm ‖riemannZeta (v t)‖] using h
end MX96
