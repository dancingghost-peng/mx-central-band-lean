import Jet79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

open scoped Topology ContDiff
theorem local_shape (hr : MX53.Room H) (hm : 0<M) (x : ℝ) :
    ∃ u v : ℝ, |v| ≤ logScale H^20/M ∧
      win H M =ᶠ[𝓝 x] fun y => smoothTransition (u+v*y) := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast hm
  have hh := hr.pos
  have hi : 2 ≤ logScale H^20 := (by linarith [hr.large] : 2 ≤ logScale H).trans
    (le_self_pow₀ hr.oneL (by decide))
  rcases lt_or_ge x M with h|h
  · refine ⟨0,logScale H^20/M,le_of_eq (abs_of_pos (by positivity)),?_⟩
    filter_upwards [gt_mem_nhds h] with y hy
    have he : 1 ≤ fall M y := by
      rw [fall,le_sub_comm,div_le_iff₀ hM]
      linarith
    rw [win,smoothTransition.one_of_one_le he,mul_one,rise,zero_add,div_mul_eq_mul_div]
  refine ⟨3,-2/M,?_,?_⟩
  · rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hM]
    exact div_le_div_of_nonneg_right hi hM.le
  have hlt : (M:ℝ)/2 < x := by linarith
  filter_upwards [lt_mem_nhds hlt] with y hy
  have he : 1 ≤ rise H M y := by
    rw [rise,le_div_iff₀ hM]
    linarith [mul_le_mul_of_nonneg_right hi (by linarith : 0≤y)]
  rw [win,smoothTransition.one_of_one_le he,one_mul,fall]
  congr 1
  ring

theorem derivative_bound (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {H M : ℕ}, MX53.Room H → 0 < M →
      ∀ x, |iteratedDeriv k (win H M) x| ≤ (logScale H^20/M)^k*C := by
  obtain ⟨C,hC,he⟩ := transition_jet k
  refine ⟨C,hC,?_⟩
  intro H M hr hm x
  obtain ⟨u,v,hv,h⟩ := local_shape hr hm x
  rw [same_deriv h k,affine,abs_mul,abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hv k) (he _) (abs_nonneg _)
    (pow_nonneg ((abs_nonneg _).trans hv) _)

end MX79

