import Area91
import Sym91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}


variable {s : ℝ} {f : ℍ → ℝ}
def transfer (f : ℍ → ℝ) (s : ℝ) (x : ℍ × ℍ) : ℝ :=
  (ball37 x.1 s).indicator f x.2

theorem total (sf : Squarefree n) (c : Continuous f) (i : Integrable f (area43 n))
    (a : ∀ (g : eff33 n) (z : ℍ), f (g • z) = f z) (e : 0<s) :
    Integrable (fun z => B37 f z s) (area43 n) ∧
    (∫ z in region33 n, B37 f z s) = ∫ z in region33 n, (2*π*s)*f z := by
  have m : Measurable (transfer f s) := by
    have h : Continuous (fun x : ℍ × ℍ => u37 x.1 x.2) := by unfold u37; fun_prop
    exact (c.measurable.comp measurable_snd).indicator (measurableSet_lt h.measurable measurable_const)
  have st (g : eff33 n) (x : ℍ × ℍ) : transfer f s (g • x) = transfer f s x := by
    change (ball37 (g • x.1) s).indicator f (g • x.2) = _
    by_cases t : cosh (dist x.2 x.1)-1 < s <;> simp [transfer,ball37,indicator,u37,dd36,a,t]
  have col (z w : ℍ) : transfer f s (z,w) = (ball37 w s).indicator (fun _ => 1) z * f w := by
    by_cases h : u37 w z < s <;> simp [transfer,ball37,indicator,show u37 z w = u37 w z by
      unfold u37; rw [dist_comm],h]
  have j (w : ℍ) : Integrable ((ball37 w s).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff (ball37meas w s)).mpr (ball37int continuous_const w e)
  have v (w : ℍ) : (∫ z, (ball37 w s).indicator (fun _ => (1:ℝ)) z) = 2*π*s := by
    rw [integral_indicator (ball37meas _ _)]
    exact area w e
  have t : IntegrableOn (transfer f s) (univ ×ˢ region33 n) planeSq36 := by
    rw [IntegrableOn,planeSq36,←Measure.prod_restrict,Measure.restrict_univ]
    apply (integrable_prod_iff' m.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with w
      simp_rw [col]
      exact (j w).mul_const _
    apply (i.norm.const_mul (2*π*s)).congr
    filter_upwards with w
    simp_rw [col,norm_mul,integral_mul_const]
    have ht (z : ℍ) : ‖(ball37 w s).indicator (fun _ => (1:ℝ)) z‖ =
        (ball37 w s).indicator (fun _ => (1:ℝ)) z := by
      by_cases u : z ∈ ball37 w s <;> simp [u]
    simp_rw [ht,v]
  have h := (fdLeft36 sf).setIntegral_eq (fdRight36 sf) st
  have d := ((fdLeft36 sf).integrableOn_iff (fdRight36 sf) st).mpr t
  rw [IntegrableOn,planeSq36,←Measure.prod_restrict,Measure.restrict_univ] at t d
  rw [planeSq36,←Measure.prod_restrict,Measure.restrict_univ,←Measure.prod_restrict,
    Measure.restrict_univ,integral_prod _ d,integral_prod_symm _ t] at h
  have row (z : ℍ) : (∫ w, transfer f s (z,w)) = B37 f z s :=
    integral_indicator (ball37meas z s)
  constructor
  · simpa only [row,area43] using! d.integral_prod_left
  simp_rw [row,col,integral_mul_const,v] at h
  exact h
end MX91
