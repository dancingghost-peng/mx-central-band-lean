import Leib27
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

variable {σ : ℂ} {L : ℝ} {p : Test}
theorem second (p : Test) (n : ℕ) :
    iteratedDeriv n p.diff.diff.f = iteratedDeriv (n+2) p.f := by
  induction n with
  | zero => simp [Test.diff,iteratedDeriv_succ]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,show n+1+2=n+2+1 by omega,iteratedDeriv_succ (n:=n+2)]
theorem next_cost (b : ∀ x ∈ tsupport p.f, ‖potential σ x‖ ≤ L^2) (i : ℕ) :
    normD (next σ p) i ≤ normD p (i+2) +
      L^2*∑ h ∈ range (i+1), (i.choose h:ℝ)*2^(i-h)*normD p h := by
  let a := σ*(4*π)^2
  have hh : ∀ x ∈ tsupport p.f, ‖weight a 2 x‖ ≤ L^2 := by rw [pot_eq] at b;exact b
  rw [← dev_eval,normD,normD,← integral_add (di p _) (dev_int ..)]
  apply integral_mono (di (next σ p) i) ((di p _).add (dev_int ..))
  intro x
  change ‖iteratedDeriv i (p.diff.diff.f+p.f*potential σ) x‖ ≤
    ‖iteratedDeriv (i+2) p.f x‖ + dev p (L^2) 2 i x
  have sm : ContDiff ℝ ∞ (p.f * weight a 2) := p.sm.mul (weight_sm _ _)
  rw [pot_eq,iteratedDeriv_add (p.diff.diff.sm.contDiffAt.of_le
    (by exact WithTop.coe_le_coe.mpr le_top)) (sm.contDiffAt.of_le
      (by exact WithTop.coe_le_coe.mpr le_top)),second]
  exact (norm_add_le ..).trans (add_le_add le_rfl (product_point (by simp) hh i x))

def start (p : Test) := ∑ i ∈ range 209, normD p i
theorem start_nn (p : Test) : 0 ≤ start p := sum_nonneg fun _ _ => nd_nn _ _
def oscillate (p : Test) (t : ℝ) : Test where
  f := p.f * weight 1 (-2*π*t*Complex.I)
  sm := p.sm.mul (weight_sm ..)
  cp := p.cp.mul_right

theorem oscillate_eq (p : Test) (t x : ℝ) :
    (oscillate p t).f x = p.f x * (𝐞 (-(t*x)):ℂ) := by
  simp only [oscillate,Pi.mul_apply,weight,one_mul,Real.fourierChar_apply]
  push_cast
  congr 2
  ring

theorem start_cost (p : Test) (t : ℝ) (i : ℕ) (hi : i ≤ 208) :
    normD (oscillate p t) i ≤ start p*(1+2*π)^208 * (1+|t|)^i := by
  let C := 2*π*|t|
  have hb : ‖-2*π*(t:ℂ)*Complex.I‖ ≤ C := by
    simp [abs_of_pos Real.pi_pos,C]
  have ha : ∀ x ∈ tsupport p.f, ‖weight 1 (-2*π*t*Complex.I) x‖ ≤ 1 := by
    intro x _
    simp [weight,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  apply (product_cost (oscillate p t) rfl hb ha i).trans
  rw [one_mul]
  have hc : 0 ≤ C := by unfold C;positivity
  have hs := start_nn p
  apply le_trans (b:= (1+C)^i * start p)
  · rw [add_pow,sum_mul]
    apply sum_le_sum
    intro h hh
    rw [one_pow,one_mul,mul_comm (C^_)]
    have H : normD p h ≤ start p :=
      single_le_sum (f:=normD p) (fun _ _ => nd_nn _ _) (mem_range.mpr
        (by have := mem_range.mp hh;omega))
    gcongr
  · rw [mul_comm, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hs
    have h : 1+C ≤ (1+2*π)*(1+|t|) := by
      unfold C;nlinarith [abs_nonneg t,Real.pi_pos]
    apply (pow_le_pow_left₀ (by positivity) h i).trans
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_right₀ (by have := Real.pi_pos;linarith) hi

end Spec

end Estimate
end MX19
