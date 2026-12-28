import Bound52
open Finset Filter
noncomputable section
namespace MX52A
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50 MX52
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}

open MeasureTheory
theorem exact_mass (s : MX48.Scale) (n : ℕ) :
    derivMass s.test n = derivMass one.test n * s.n * ((s.n:ℝ)⁻¹^n) := by
  have hi (p : Test) : ((Test.diff^[n]) p).f = iteratedDeriv n p.f := by
    have he : (Test.diff^[n]) p = diffN p n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl
    rw [he,dn]
  have hp : 0 < (s.n:ℝ) := by exact_mod_cast s.pos
  have h : s.test.f = fun y => one.test.f ((s.n:ℝ)⁻¹*y) := by
    funext y;rw [←div_eq_inv_mul];exact congrArg Complex.ofReal (scale_bump s y)
  rw [derivMass,derivMass,hi,hi,h]
  have hd : ContDiff ℝ n one.test.f := one.test.sm.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  simp_rw [iteratedDeriv_comp_const_smul hd,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (s.n:ℝ)⁻¹^n),←div_eq_inv_mul]
  rw [integral_const_mul,Measure.integral_comp_div (fun y => ‖iteratedDeriv n one.test.f y‖),
    abs_of_pos hp,smul_eq_mul]
  ring

def gain : ℝ := α/2
def firstLoss (H : ℕ) := (H:ℝ)^(-40:ℝ)
def Prep (H m : ℕ) := MX52.order ≤ m ∧
  10 ≤ (H:ℝ)^gain ∧ derivMass one.test (m+2)*Z ≤ H

theorem prep {m : ℕ} (hm : MX52.order ≤ m) : ∀ᶠ H in atTop, Prep H m := by
  have hg : 0 < 600*gain := by unfold gain α;norm_num
  filter_upwards [slow_log hg 10 0,eventually_ge_atTop ⌈derivMass one.test (m+2)*Z⌉₊] with H hs hh
  rw [pow_zero,mul_one,slack,show 600*gain/600 = gain by ring] at hs
  exact ⟨hm,hs,(Nat.le_ceil _).trans (by exact_mod_cast hh)⟩

theorem first_ratio {m q : ℕ} (f : Frame H i d) (p : Prep H m) (hq : q ≤ 5*(Qs d).n) :
    (1:ℝ)*q/((M H i).n*(firstCut H i d:ℝ)) ≤ (H:ℝ)^(-gain) := by
  have hh := zero_lt_one.trans f.h
  have hm := (M H i).pos
  have hu := f.first_info.1
  have h₁ : (1:ℝ) ≤ firstCut H i d := by exact_mod_cast hu
  have h₂ : (Qs d).n*(H:ℝ)^α/(M H i).n < (firstCut H i d:ℝ)+1 :=
    Nat.lt_floor_add_one _
  have h₃ := (div_lt_iff₀ (by positivity)).mp h₂
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(H:ℝ)^α)
  calc
    _ ≤ 5*((Qs d).n*(H:ℝ)^α) := by
      rw [←mul_assoc,one_mul];gcongr;exact_mod_cast hq
    _ ≤ 10*((M H i).n*(firstCut H i d:ℝ)) := by
      linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) (M H i).n)]
    _ ≤ (H:ℝ)^gain*((M H i).n*(firstCut H i d:ℝ)) := by gcongr;exact p.2.1
    _ = _ := by rw [mul_right_comm ((H:ℝ)^(-gain)),←rpow_add hh,show -gain+α = gain by unfold gain;ring]
end MX52A
