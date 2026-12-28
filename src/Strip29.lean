import Line29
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

def box29 := Complex.re ⁻¹' Set.Icc (1/2) (31/2)
def tile29 (n : ℕ) := Complex.re ⁻¹' Set.Icc (1/2+n) (1/2+n+1)
theorem tile_sub {n : ℕ} (hn : n < 15) : tile29 n ⊆ box29 := by
  intro z hz
  have h : (n:ℝ) ≤ 14 := by exact_mod_cast (show n ≤ 14 by omega)
  obtain ⟨a,b⟩ := hz
  constructor <;> linarith [(Nat.cast_nonneg (α:=ℝ) n)]

theorem strip29 {n : ℕ} {f : ℂ → ℂ} {C : ℝ}
    (hd : ∀ z ∈ tile29 n, DifferentiableAt ℂ f z)
    (hg : Slow Complex.im (tile29 n) f)
    (ha : ∀ z : ℂ, z.re = 1/2+n → ‖f z‖ ≤ C)
    (hb : ∀ z : ℂ, z.re = 1/2+n+1 → ‖f z‖ ≤ C)
    {w : ℂ} (hw : w ∈ tile29 n) : ‖f w‖ ≤ C := by
  have h : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo (1/2+n) (1/2+n+1)) := by
    apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_preimage_re,closure_Ioo (by linarith : (1/2:ℝ)+n ≠ 1/2+n+1)]
    exact fun z hz => (hd z hz).differentiableWithinAt
  apply PhragmenLindelof.vertical_strip h _ ha hb hw.1 hw.2
  obtain ⟨K,b,hK,h₀,e⟩ := hg
  refine ⟨1,by rw [add_sub_cancel_left,div_one];linarith [Real.two_le_pi],b,?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨K,?_⟩
  rw [eventually_inf_principal]
  apply Eventually.of_forall
  intro z hz
  exact (e z (Set.Ioo_subset_Icc_self hz)).trans (by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,one_mul]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hK
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |z.im|]) h₀)

end Spec

end Estimate
end MX19
