import Budget76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

open MX73 (once goodV)
open MX75 (chosen)
open MX72 (switched)
variable {y z w a b i j : ℕ}

def fl (x : ℝ) := ⌊exp x⌋₊
def guard (L B : ℝ) := (|B|+600)*log L

theorem smallfl (x : ℝ) : (fl x:ℝ) ≤ exp x := Nat.floor_le (exp_pos x).le
theorem sucfl (x : ℝ) : exp x ≤ (↑(fl x + 1 : ℕ):ℝ) := by
  rw [Nat.cast_add,Nat.cast_one];exact (Nat.lt_floor_add_one _).le
theorem largefl {x : ℝ} (h : 0 ≤ x) : exp (x-1) ≤ (fl x:ℝ) := by
  have hh : (1:ℝ) ≤ fl x := by
    exact_mod_cast (Nat.floor_pos.mpr (one_le_exp_iff.mpr h) : 0 < fl x)
  have hi := sucfl x
  push_cast at hi
  rw [exp_sub, div_le_iff₀ (exp_pos _)]
  nlinarith [add_one_le_exp (1:ℝ)]
theorem mono_fl {x y : ℝ} (h : x ≤ y) : fl x ≤ fl y :=
  Nat.floor_mono (exp_le_exp.mpr h)
theorem bigfl {x : ℝ} (h : 2 ≤ x) : 1 < fl x ∧ 1 ≤ log (fl x) := by
  have he := (exp_le_exp.mpr (by linarith : (1:ℝ) ≤ x-1)).trans (largefl (by linarith))
  have hm : (1:ℝ) < fl x := (one_lt_exp_iff.mpr one_pos).trans_le he
  refine ⟨by exact_mod_cast hm, ?_⟩
  simpa using log_le_log (exp_pos _) he

theorem grow76 : Tendsto logScale atTop atTop :=
  tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
    (by norm_num : (0:ℝ)<2))

theorem exceed {e : ℝ} (he : 0 < e) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C*log L ≤ L^e := by
  filter_upwards [eventually_ge_atTop 1,
    (isLittleO_log_rpow_atTop he).bound (show 0 < 1/(|C|+1) by positivity)]
    with L hL h
  have hp : 0 < L := by linarith
  rw [norm_of_nonneg (log_nonneg hL),norm_of_nonneg (by positivity),one_div,inv_mul_eq_div] at h
  have hh := (le_div_iff₀ (by positivity : 0 < |C|+1)).mp h
  nlinarith [le_abs_self C,log_nonneg hL]
theorem powergap {e f : ℝ} (h : e < f) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C*L^e ≤ L^f := by
  filter_upwards [eventually_ge_atTop 1,(tendsto_rpow_atTop (sub_pos.mpr h)).eventually
    (eventually_ge_atTop C)] with L hL h'
  have hp : 0 < L := by linarith
  change C ≤ L^(f-e) at h'
  rw [Real.rpow_sub hp] at h'
  exact (le_div_iff₀ (by positivity)).mp h'

structure Suitable (L B s a b c : ℝ) (k : ℕ) : Prop where
  large : 1 ≤ log L
  tiny : 10*guard L B ≤ s
  sa : s ≤ a
  ab : a ≤ b
  bc : b ≤ c
  cap : c ≤ 12/1000*L
  alpha : (↑(2*k:ℕ):ℝ)*a ≤ b/4
  beta : (↑(2*k:ℕ):ℝ)*c ≤ L/10

end MX76
