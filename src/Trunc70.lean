import Phase70
open Finset Filter
noncomputable section
namespace MX70
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}

open MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX49 MX50 MX52 MX52A Real

variable {i : Shape}
theorem first_ratio {m q : ℕ} (f : MX66G.Frame H i d) (p : Prep H m) (hq : q ≤ 5*(Qs d).n) :
    (1:ℝ)*q/(i.m.n*(freq H i d:ℝ)) ≤ (H:ℝ)^(-gain) := by
  have hh := zero_lt_one.trans f.h
  have hm := i.m.pos
  have hu := f.first_info.1
  have h₁ : (1:ℝ) ≤ freq H i d := by exact_mod_cast hu
  have h₂ : (Qs d).n*(H:ℝ)^α/i.m.n < (freq H i d:ℝ)+1 :=
    Nat.lt_floor_add_one _
  have h₃ := (div_lt_iff₀ (by positivity)).mp h₂
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(H:ℝ)^α)
  calc
    _ ≤ 5*((Qs d).n*(H:ℝ)^α) := by
      rw [←mul_assoc,one_mul];gcongr;exact_mod_cast hq
    _ ≤ 10*(i.m.n*(freq H i d:ℝ)) := by
      linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) i.m.n)]
    _ ≤ (H:ℝ)^gain*(i.m.n*(freq H i d:ℝ)) := by gcongr;exact p.2.1
    _ = _ := by rw [mul_right_comm ((H:ℝ)^(-gain)),←rpow_add hh,show -gain+α = gain by unfold gain;ring]

variable {m : ℕ}
theorem first_fee {q : ℕ} (f : MX66G.Frame H i d) (p : Prep H m) (hl : 0 < q) (hq : q ≤ 5*(Qs d).n) :
    highFee i.m.test q (freq H i d) m * Z ≤ firstLoss H := by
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
  have he := exact_mass i.m (m+2)
  have ha := derivMass_nonneg one.test (m+2)
  have hz := Z_nonneg
  have hm : (i.m.n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast i.m.pos)
  have hb := fee_nonneg i.m.test (by positivity : 0 < (q:ℝ))
    (by positivity : 0 < (freq H i d:ℝ)) m
  have hg := first_ratio f p hq
  have hc := p.2.2
  have hn : (10000000000000:ℝ) ≤ m := by exact_mod_cast p.1
  apply le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb hl') hz)
  apply le_trans (telescope i.m.test (L:=1) (Q:=i.m.n) (C:=derivMass one.test (m+2))
    m (by positivity) (by positivity) (by rw [one_pow,mul_one,he]))
  apply le_trans (b:=(H:ℝ)*((H:ℝ)^3)^2*1*1^2*((H:ℝ)^(-gain))^m)
  · gcongr ?_ * ?_^2 * ?_ * _ * ?_^m
  rw [show (H:ℝ)*((H:ℝ)^3)^2*1*1^2 = (H:ℝ)^7 by ring,←rpow_mul_natCast hp.le,
      ←rpow_natCast,←rpow_add hp]
  apply rpow_le_rpow_of_exponent_le hh.le
  unfold gain α;push_cast;linarith

theorem lowTail (f : MX66G.Frame H i d) (p : Prep H MX52.order)
    (hq : q ∈ MX69.modSet X d) (y : ℕ) :
    ‖MX69.testHigh i X q y - MX19.partialHigh X q y i.m.test (frequencies (freq H i d))‖ ≤
      firstLoss H := by
  have hu := f.first_info.1
  have hl := f.location.1
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hp : 0 < q := by omega
  exact (first_cut i.m.test hp X y (by positivity : 0 < (freq H i d:ℝ))
    MX52.order _ (freq_out _)).trans (first_fee f p hp h₂)
end MX70
