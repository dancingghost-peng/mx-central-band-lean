import Reduce93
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

def inv_weight (z : ℍ) : ℂ := (ht z : ℂ)⁻¹
theorem height_pos (z : ℍ) : 0<ht z := by linarith [ht_low z]
theorem wt_le (z : ℍ) : ‖inv_weight z‖ ≤ 2 := by
  rw [inv_weight,norm_inv,Complex.norm_real,Real.norm_of_nonneg (height_pos z).le,
    inv_le_iff_one_le_mul₀ (height_pos z)]
  linarith [ht_low z]
theorem wt_int (x : H n) : MemLp (fun z => inv_weight z * x z) 2 (area43 n) := by
  have m : Measurable inv_weight := (Complex.measurable_ofReal.comp ht_meas).inv
  apply (Lp.memLp x).of_le_mul (m.mul (Lp.stronglyMeasurable x).measurable).aestronglyMeasurable
    (c:=(2:ℝ))
  filter_upwards with z
  change ‖inv_weight z * x z‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (wt_le z) (norm_nonneg _)

def times (x : H n) := (wt_int x).toLp _
theorem times_ae (x : H n) : ∀ᵐ z ∂area43 n, times x z = inv_weight z*x z :=
  (wt_int x).coeFn_toLp
def divide (n : ℕ) : H n →L[ℂ] H n :=
  LinearMap.mkContinuous
    { toFun := times
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [times_ae (x+y),times_ae x,times_ae y,Lp.coeFn_add x y,
          Lp.coeFn_add (times x) (times y)] with z a b c d e
        simp only [a,e,d,Pi.add_apply,b,c,mul_add]
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [times_ae (c • x),times_ae x,Lp.coeFn_smul c x,
          Lp.coeFn_smul c (times x)] with z a b d e
        simp only [RingHom.id_apply,a,e,d,Pi.smul_apply,b,smul_eq_mul]
        ring }
    2 (by
      intro x
      have h : ‖times x‖ ≤ ‖(2:ℂ) • x‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [times_ae x,Lp.coeFn_smul (2:ℂ) x] with z a b
        rw [a,b,norm_mul,Pi.smul_apply,norm_smul]
        simpa using mul_le_mul_of_nonneg_right (wt_le z) (norm_nonneg (x z))
      simpa [norm_smul] using h)
theorem divide_mul (x : H n) : ∀ᵐ z ∂area43 n, (ht z:ℂ)*divide n x z = x z := by
  filter_upwards [times_ae x] with z a
  change (ht z:ℂ)*times x z = _
  rw [a,inv_weight,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (height_pos z).ne')]
end MX93
