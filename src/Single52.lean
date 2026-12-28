import First52
open Finset Filter
noncomputable section
namespace MX52A
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50 MX52
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}

variable {m : ℕ}
theorem first_fee {q : ℕ} (f : Frame H i d) (p : Prep H m) (hl : 0 < q) (hq : q ≤ 5*(Qs d).n) :
    highFee (M H i).test q (firstCut H i d) m * Z ≤ firstLoss H := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hu := f.first_info.1
  have hl' : (1:ℝ) ≤ q := by exact_mod_cast hl
  have hq' : (q:ℝ) ≤ (H:ℝ)^3 := by
    have hr := (logb_le_iff_le_rpow hh (by exact_mod_cast (Qs d).pos : (0:ℝ)<(Qs d).n)).mp
      (le_trans f.q.2 (by unfold ε;norm_num : (1:ℝ)/2+2*ε ≤ 1))
    rw [rpow_one] at hr
    have hb : (4:ℝ) ≤ H := by exact_mod_cast f.big
    have ht : (5:ℝ) ≤ (H:ℝ)^2 := le_trans (by norm_num : (5:ℝ) ≤ 4^2) (by gcongr)
    rw [show (H:ℝ)^3 = (H:ℝ)^2*H by ring]
    apply le_trans (by exact_mod_cast hq : (q:ℝ) ≤ 5*(Qs d).n)
    gcongr
  have he := exact_mass (M H i) (m+2)
  have ha := derivMass_nonneg one.test (m+2)
  have hz := Z_nonneg
  have hm : ((M H i).n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (M H i).pos)
  have hb := fee_nonneg (M H i).test (by positivity : 0 < (q:ℝ))
    (by positivity : 0 < (firstCut H i d:ℝ)) m
  have hg := first_ratio f p hq
  have hc := p.2.2
  have hn : (10000000000000:ℝ) ≤ m := by exact_mod_cast p.1
  apply le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb hl') hz)
  apply le_trans (telescope (M H i).test (L:=1) (Q:=(M H i).n) (C:=derivMass one.test (m+2))
    m (by positivity) (by positivity) (by rw [one_pow,mul_one,he]))
  apply le_trans (b:=(H:ℝ)*((H:ℝ)^3)^2*1*1^2*((H:ℝ)^(-gain))^m)
  · gcongr ?_ * ?_^2 * ?_ * _ * ?_^m
  rw [show (H:ℝ)*((H:ℝ)^3)^2*1*1^2 = (H:ℝ)^7 by ring,←rpow_mul_natCast hp.le,
      ←rpow_natCast,←rpow_add hp]
  apply rpow_le_rpow_of_exponent_le hh.le
  unfold gain α;push_cast;linarith
end MX52A
