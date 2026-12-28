import End41
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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
variable {N x y c : ℕ} {sg : ℤ} {s : Seeds32} {ν : ℝ} {H₀ : ℝ → ℂ}
open MX18 MX
/-- BK uses dz/z on the positive half-line. -/
def mell42 (H J : ℝ → ℂ) := ∫ z in Set.Ioi (0:ℝ), z⁻¹ • (H z * J z)

theorem mell_exp42 (H J : ℝ → ℂ) : mell42 H J = transform H 0 J := by
  have t := integral_image_eq_integral_abs_deriv_smul (f:=Real.exp) (f':=Real.exp)
    (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)) (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn (fun z : ℝ => z⁻¹ • (H z * J z))
  rw [Set.image_univ,Real.range_exp,setIntegral_univ] at t
  rw [mell42,t,transform,pair]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos z),smul_inv_smul₀ (Real.exp_pos z).ne']
  simp [shiftTest]

/-- Recover a simultaneous cutoff from a classical untruncated formula. -/
theorem limit42 {ι : Type} [Countable ι] {f : ι → ℂ} {g : DivAt N → ℝ → ℂ} {w : ℂ}
    (sf : Summable fun i => ‖f i‖) (ig : ∀ m, Integrable (g m))
    (a : (∑' i, f i) + (∑ m, ∫ u, g m u) = w) : Limit32 f g w := by
  obtain ⟨S,h⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  have d : Tendsto (fun n : ℕ => ∑ m, ∫ u in -(n:ℝ)..(n:ℝ), g m u)
      atTop (𝓝 (∑ m, ∫ u, g m u)) :=
    tendsto_finsetSum _ (fun m _ =>
      intervalIntegral_tendsto_integral (ig m) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        tendsto_natCast_atTop_atTop)
  exact ⟨S,h,by rw [← a];exact ((sf.of_norm.hasSum.comp h).add d)⟩
end Spec
end Estimate
end MX19
