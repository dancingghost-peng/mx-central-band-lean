import End59
import Column50
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {H : ℕ}

theorem erase_inverse {c B : ℕ} (hc : 0 < c) (hb : B.Coprime c) (m : ℤ) :
    signedKl (m*Nat.gcdA B c) 0 c = signedKl m 0 c := by
  have e := Nat.gcd_eq_gcd_ab B c
  rw [hb.gcd_eq_one,Nat.cast_one] at e
  rw [MX50.ram_formula hc,MX50.ram_formula hc]
  apply sum_congr rfl
  intro t ht
  have hd : (t:ℤ) ∣ c := Int.natCast_dvd_natCast.mpr (Nat.mem_divisors.mp ht).1
  have h : t ∣ (m*Nat.gcdA B c).natAbs ↔ t ∣ m.natAbs := by
    rw [←Int.natAbs_natCast (n:=t),Int.natAbs_dvd_natAbs,Int.natAbs_dvd_natAbs]
    refine ⟨?_,fun h => dvd_mul_of_dvd_left h _⟩
    intro h
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := hd
    exact ⟨B*u+m*v*Nat.gcdB B c,by linear_combination m*e+(B:ℤ)*hu+m*Nat.gcdB B c*hv⟩
  simp only [h]

theorem zero_entry :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℕ} (v : Row H),
    ‖v.dual 0‖ ≤ C*v.Y/((v.k:ℝ)*v.P)*‖signedKl (-v.A*v.D) 0 (v.k*v.P)‖ := by
  obtain ⟨C,hc,h⟩ := line_mass 0
  refine ⟨C,hc,?_⟩
  intro H v
  have he := h (v.p.test v.y) v.sm.hl (by norm_num : (0:ℝ)<1)
    (test_data v.sm v.low v.high)
  have hf := MX19.homogeneous (v.p.test v.y) 0 0
  rw [pow_zero,one_mul] at hf
  simp only [pow_zero,mul_one] at he
  rw [Row.dual,freq,erase_inverse (Nat.mul_pos v.hk v.hp) v.hb]
  simp only [Int.cast_zero,mul_zero,zero_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos v.hy,show ‖move v.P v.σ v.u 0‖ = 1 from Circle.norm_coe _,one_mul,
    norm_div,Complex.norm_natCast,Nat.cast_mul]
  calc
    _ ≤ v.Y*C*(‖signedKl (-v.A*v.D) 0 (v.k*v.P)‖ / ((v.k:ℝ)*v.P)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf.trans he) v.hy.le) (by positivity)
    _ = _ := by ring

end MX59
