import Interval93
import Mean93
import Budget93
import Energy93
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX93
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {f : ℍ → ℂ}

theorem h_deriv (j : Jet f) (w : ℍ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (w.im:ℂ) * f (u +ᵥ w)) (grad 1 f (t +ᵥ w)) t := by
  have a : HasDerivAt (fun u : ℝ => ((u +ᵥ w : ℍ) : ℂ)) (1:ℂ) t :=
    by simpa only [UpperHalfPlane.coe_vadd,Complex.ofRealCLM_apply,Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x:=t)).add_const (w:ℂ)
  have q := ((j.df (t +ᵥ w)).hasFDerivAt.comp_hasDerivAt t a).const_mul (w.im:ℂ)
  simpa only [Function.comp_def,flat_val,grd j,UpperHalfPlane.vadd_im] using! q

theorem along (j : Jet f) (z : ℍ) :
    let d := fun t : ℝ => grad 1 (shift (tag z) f) (t +ᵥ base z)
    Continuous d ∧ (∀ t, HasDerivAt (fun s => ((base z).im:ℂ) * walk z f s) (d t) t) ∧
    ∀ t, ‖d t‖^2 ≤ E f (location z t) := by
  have p := j.shifted (tag z)
  refine ⟨(p.gc 1).comp ?_,h_deriv p (base z),fun t => ?_⟩
  · apply continuous_induced_rng.mpr
    simp only [Function.comp_def,UpperHalfPlane.coe_vadd]
    fun_prop
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (j.trans _ _)

def loss (n : ℕ) (f : ℍ → ℂ) (z : ℍ) := (ht z:ℂ)*(f z - avg n f z)
theorem head (sf : Squarefree n) (j : Jet f) (c : Continuous f) (z : ℍ) (h : good z) :
    ‖loss n f z‖^2 ≤ (n:ℝ) * run n (E f) z := by
  have p : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero
  obtain ⟨d,t,e⟩ := along j z
  have q := interval_gap p (continuous_const.mul (walk_c c z)) d t
  have b : live z := by by_contra m; simp [good,ht,m] at h
  have i : walk z f 0 = f z := by rw [walk,location,slide,zero_vadd,restore]
  have a := (moved_c j.ec z).intervalIntegrable (μ:=volume) 0 (n:ℝ)
  simp only [Pi.mul_apply,Complex.ofReal_natCast] at q
  rw [intervalIntegral.integral_const_mul,i,mul_div_assoc,←mul_sub] at q
  simp only [intervalIntegral.integral_of_le p.le] at q
  rw [loss,avg,if_pos h,ht,if_pos b,intervalIntegral.integral_of_le p.le]
  apply q.trans
  apply mul_le_mul_of_nonneg_left _ p.le
  apply integral_mono ((d.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (a.1)
  intro x
  simpa [moved,h] using e x

theorem loss_bound (sf : Squarefree n) (j : Jet f) (c : Continuous f) (z : ℍ) :
    ‖loss n f z‖^2 ≤ ‖f z‖^2 + (n:ℝ)*run n (E f) z := by
  by_cases h : good z
  · exact (head sf j c z h).trans (le_add_of_nonneg_left (sq_nonneg _))
  apply le_add_of_le_of_nonneg _ (mul_nonneg (Nat.cast_nonneg _) (run_pos n (Epos f) z))
  rw [loss,avg,if_neg h,sub_zero,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by linarith [ht_low z] : 0≤ht z)]
  exact pow_le_pow_left₀ (mul_nonneg (by linarith [ht_low z]) (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) (le_of_not_gt h)) 2
end MX93
