import Transport93
import Bounded93
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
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

variable {f g : ℍ → ℂ}
def walk (z : ℍ) (f : ℍ → ℂ) (t : ℝ) := f (location z t)
theorem walk_c (c : Continuous f) (z : ℍ) : Continuous (walk z f) := by
  have b : Continuous (fun t : ℝ => t +ᵥ base z) := by
    apply continuous_induced_rng.mpr
    simp only [Function.comp_def,UpperHalfPlane.coe_vadd]
    fun_prop
  exact c.comp ((gIso36 (tag z)).continuous.comp b)
def avg (n : ℕ) (f : ℍ → ℂ) (z : ℍ) :=
  if good z then (∫ t in (0:ℝ)..n, walk z f t)/(n:ℂ) else 0
theorem walk_meas (c : Continuous f) (t : ℝ) : Measurable (fun z => if good z then walk z f t else 0) := by
  refine on_cells _ 0 (fun z h => ?_) (fun a => ⟨_,
    (c.measurable.comp (slide_mp a t).measurable).indicator
      (measurableSet_lt (f:=fun _ : ℍ => (1:ℝ)) measurable_const UpperHalfPlane.continuous_im.measurable),
      fun w h => ?_⟩)
  · simp [good,ht,h]
  simp only [walk,good,indicator,ht_cell _ h,loc_cell _ _ h,mem_ofPred_eq,Function.comp_apply]

theorem avg_meas (n : ℕ) (c : Continuous f) : Measurable (avg n f) := by
  let v (t : ℝ) (z : ℍ) := if good z then walk z f t else 0
  have d (z : ℍ) : Continuous (fun t => v t z) := by
    by_cases u : good z
    · simpa [v,u] using walk_c c z
    simp [v,u];exact continuous_const
  have j := measurable_uncurry_of_continuous_of_measurable (u:=v) d (walk_meas c)
  have b : avg n f = (fun z => (∫ t in Ioc (0:ℝ) (n:ℝ), v t z)/(n:ℂ)) := by
    funext z
    by_cases h : good z <;> simp [avg,h,v,intervalIntegral.integral_of_le (Nat.cast_nonneg _)]
  rw [b]
  exact (j.stronglyMeasurable.integral_prod_left' (μ:=volume.restrict (Ioc (0:ℝ) (n:ℝ)))).measurable.div_const _

theorem avg_add (n : ℕ) (c : Continuous f) (b : Continuous g) :
    avg n (f+g) = avg n f + avg n g := by
  funext z
  have a : walk z (f+g) = fun t => walk z f t + walk z g t := rfl
  by_cases h : good z
  · simp only [Pi.add_apply,avg,if_pos h,a,intervalIntegral.integral_add
      ((walk_c c z).intervalIntegrable _ _) ((walk_c b z).intervalIntegrable _ _),add_div]
  simp [avg,h]
theorem avg_smul (n : ℕ) (d : ℂ) : avg n (d • f) = d • avg n f := by
  funext z
  have a : walk z (d • f) = fun t => d * walk z f t := rfl
  by_cases h : good z <;> simp [avg,h,a,intervalIntegral.integral_const_mul,mul_div_assoc]

theorem avg_zero (n : ℕ) : avg n 0 = 0 := by ext; simp [avg,walk]
theorem avg_cusp (c : AtCusps38 n false 0 f) : avg n f = 0 := by
  funext z
  let w := base z
  let l := line38 (Slash33 false 0 (tag z) f) w.im_pos
  have a : walk z f = fun t => l (w.re + t) := by
    funext t
    have i : t +ᵥ base z = point38 (w.re+t) w.im_pos := by
      apply UpperHalfPlane.ext;apply Complex.ext <;> simp [UpperHalfPlane.coe_vadd,point38,w,add_comm]
    rw [walk,location,slide,i]
    simp [l,Slash33,line38,phase33]
  have b : (∫ t in (0:ℝ)..n, walk z f t) = 0 := by
    rw [a,intervalIntegral.integral_comp_add_left,add_zero,
      (atCusp38 c.auto (tag z) w.im_pos).intervalIntegral_add_eq w.re 0,zero_add]
    exact c.vanish _ _
  simp [avg,b]
end MX93
