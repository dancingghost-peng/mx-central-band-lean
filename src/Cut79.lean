import Core79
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

open scoped ContDiff
def pad (M : ℕ) := M + M/2
def rise (H M : ℕ) (x : ℝ) := (logScale H)^20*x/(M:ℝ)
def fall (M : ℕ) (x : ℝ) := 3-2*x/(M:ℝ)
def win (H M : ℕ) (x : ℝ) := Real.smoothTransition (rise H M x) * Real.smoothTransition (fall M x)
theorem win_rng (H M : ℕ) (x : ℝ) : 0 ≤ win H M x ∧ win H M x ≤ 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩
theorem win_smooth (H M : ℕ) : ContDiff ℝ ∞ (win H M) := by
  exact (smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (rise H M) by unfold rise;fun_prop)).mul
    (smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fall M) by unfold fall;fun_prop))
theorem outside {x : ℝ} (hm : 0<M) (h : x ≤ 0 ∨ 3*M ≤ 2*x) : win H M x = 0 := by
  unfold win
  rcases h with h|h
  · rw [smoothTransition.zero_of_nonpos (show rise H M x ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) (Nat.cast_nonneg _)),zero_mul]
  rw [smoothTransition.zero_of_nonpos (show fall M x ≤ 0 from sub_nonpos.mpr
    ((le_div_iff₀ (by positivity : 0 < (M:ℝ))).mpr h)),mul_zero]
theorem win_support (H : ℕ) (hm : 0<M) : HasCompactSupport (win H M) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(0:ℝ)) (b:=3*M/2))
  intro x hx
  apply Set.mem_Icc.mpr
  constructor
  · exact le_of_not_gt fun h => hx (outside hm (.inl h.le))
  exact le_of_not_gt fun h => hx (outside hm (.inr (by linarith)))

def test (H M : ℕ) (hm : 0<M) : MX18.Test where
  f x := win H M x
  sm := Complex.ofRealCLM.contDiff.comp (win_smooth H M)
  cp := (win_support H hm).comp_left (show Complex.ofReal 0 = 0 by simp)

theorem crop (H : ℕ) (hm : 0<M) (i : ℤ) (hi : i < 1 ∨ (pad M : ℤ) < i) :
    win H M i = 0 := by
  apply outside hm
  unfold pad at hi
  rcases hi with h|h
  · left;exact_mod_cast (by omega : i ≤ 0)
  right
  exact_mod_cast (by omega : 3*(M:ℤ) ≤ 2*i)

end MX79

