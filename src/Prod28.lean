import Fold28
import Tail28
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

theorem loss_pos {y : ℝ} (hy : 0 < y) : 0 < loss y := by unfold loss;positivity

theorem piece_cost {T : ℝ} (ht : 1 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → ∀ t : ℝ, ‖piece T y t‖ ≤ C*fading t*loss y := by
  have hg : Slow id Set.univ (fun t : ℝ => (Complex.Gamma (ji t))⁻¹) := by
    apply slow_recip 1 (M:=1) (A:=1) (B:=2)
    · intro p _;norm_num [ji]
    · intro p _;unfold ji;apply (norm_add_le ..).trans
      rw [norm_div,norm_one,Complex.norm_ofNat,norm_mul,norm_mul,Complex.norm_I,Complex.norm_ofNat,
        Complex.norm_real,Real.norm_eq_abs]
      simp only [id_eq];linarith
  have l : Slow id Set.univ (fun t : ℝ => (↑(22*(1+4*|t|):ℝ):ℂ)) := by
    apply slow_linear (A:=22) (B:=88)
    intro t _
    rw [Complex.norm_of_nonneg (by positivity)];simp only [id_eq];exact le_of_eq (by ring)
  obtain ⟨C,hC,h⟩ := cool ht (g:=fun u : ℝ => (u:ℂ)) (fun u _ => by simp [zone])
    (fun _ _ => rfl) (((slow_const Jcoef).mul hg).mul l)
  refine ⟨C,hC,fun y hy t => ?_⟩
  have e := h t (Set.mem_univ _)
  simp only [norm_mul,Complex.norm_of_nonneg (by positivity : 0 ≤ 22*(1+4*|t|))] at e
  have p : ‖Complex.exp (((Real.log (2*π):ℂ)+Real.log y)*(2*Complex.I*t))‖ = 1 := by
    rw [Complex.norm_exp];simp [Complex.mul_re,Complex.mul_im]
  rw [piece,JF,norm_mul,norm_mul,norm_mul,norm_mul,p,mul_one]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (avg_angular hy t) (by positivity)) (norm_nonneg _)).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right e (loss_pos hy).le)

def yCost (a y : ℝ) := y^(a-1)*loss y
theorem cost_int {a : ℝ} (ha : 0 < a) (hb : a < 1/3) :
    IntegrableOn (yCost a) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num),integrableOn_union]
  constructor
  · have he := (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1)
      (show -1 < a-1 by linarith))
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp he).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [yCost,loss,min_eq_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy.1 hy.2
      (by norm_num)),mul_one]
  · apply (integrableOn_Ioi_rpow_of_lt (show a-1 + -(1/3) < -1 by linarith) zero_lt_one).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have h1 : 1 ≤ y := (Set.mem_Ioi.mp hy).le
    rw [yCost,loss,min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)),
      Real.rpow_add (zero_lt_one.trans_le h1)]

end Spec

end Estimate
end MX19
