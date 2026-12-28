import Transfer79
import Limit79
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

def samples (H M : ℕ) := ∑ m ∈ Icc 1 (pad M), curve H M m
theorem sample_bounds (H M : ℕ) : 0 ≤ samples H M ∧ samples H M ≤ pad M := by
  refine ⟨sum_nonneg fun m _ => (win_rng ..).1,?_⟩
  apply (sum_le_sum (g:=fun _ => (1:ℝ)) fun _ _ => (win_rng ..).2).trans
  simp

theorem saving (e : Env H 0) (hu : X < 2*H) :
    20 * (2*ell X^2)^2 ≤ logScale H^(6:ℝ) := by
  have h2 := e.c (by norm_num) MX76.twoG
  have h20 : (20:ℝ) ≤ MX76.G76 := by
    unfold MX76.G76
    apply le_trans _ (le_add_of_nonneg_right (exp_pos _).le)
    exact (show (20:ℝ) ≤ 2^(5:ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by decide))
  have hm : U H (20 * (2*ell X^2)^2) 0 6 :=
    ((e.c (by norm_num) h20).mul ((h2.mul ((e.logplus hu).npow 2)).npow 2)).relax
      (by norm_num) (by norm_num [slack76])
  simpa using hm.le

theorem price_model (e : Env H 0) (hu : X < 2*H) (hs : pad M * N ≤ H) :
    samples H M * (20*(N:ℝ)^2/logScale H^(3400:ℝ) * (2*ell X^2)^2) ≤
      (H:ℝ)*N/logScale H^(3394:ℝ) := by
  have hp := e.room.pos
  have hn : samples H M * N ≤ H :=
    (mul_le_mul_of_nonneg_right (sample_bounds H M).2 (Nat.cast_nonneg N)).trans
      (by exact_mod_cast hs)
  have hi := mul_le_mul (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg N)) (saving e hu)
    (by positivity : 0 ≤ 20*(2*ell X^2)^2) (by positivity)
  rw [show (3400:ℝ)=6+3394 by norm_num,Real.rpow_add hp]
  calc
    _ = (samples H M * N * N * (20 * (2*ell X^2)^2)) /
          (logScale H^(6:ℝ)*logScale H^(3394:ℝ)) := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right hi (by positivity)).trans_eq (by
      rw [←div_div,mul_div_cancel_right₀ _ (by positivity)])

end MX79

