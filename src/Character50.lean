import Mobius23
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

open Real
theorem integral_char (x : ℝ) : (𝐞 x:ℂ) = 1 ↔ ∃ n : ℤ, x = n := by
  rw [fourierChar_apply, Complex.exp_eq_one_iff]
  have hp : (2:ℂ)*π*Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast pi_pos.ne')) Complex.I_ne_zero
  apply exists_congr
  intro n
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat,
    show 2*(π:ℂ)*x*Complex.I = x*(2*(π:ℂ)*Complex.I) by ring,
    mul_left_inj' hp]
  exact_mod_cast Iff.rfl

theorem char_pow (x : ℝ) (m : ℕ) : (𝐞 x:ℂ)^m = (𝐞 (m*x):ℂ) := by
  rw [← Circle.coe_pow,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]

theorem char_sum (n : ℤ) {m : ℕ} (hm : 0 < m) :
    (∑ i ∈ range m, (𝐞 (n*i/(m:ℝ)):ℂ)) =
      if m ∣ n.natAbs then (m:ℂ) else 0 := by
  let z : ℂ := 𝐞 (n/(m:ℝ))
  have he : z = 1 ↔ m ∣ n.natAbs := by
    change (𝐞 (n/(m:ℝ)):ℂ) = 1 ↔ _
    rw [integral_char,← Int.natAbs_natCast (n:=m),Int.natAbs_dvd_natAbs]
    constructor
    · rintro ⟨u,hu⟩
      rw [div_eq_iff (by positivity),mul_comm] at hu
      exact ⟨u,by exact_mod_cast hu⟩
    · rintro ⟨u,hu⟩
      exact ⟨u,by rw [div_eq_iff (by positivity),mul_comm]; exact_mod_cast hu⟩
  have hb : z^m = 1 := by
    unfold z
    rw [char_pow,integral_char]
    exact ⟨n,by field_simp⟩
  rw [sum_congr rfl (g:=fun i => z^i) (by intro i _; unfold z; rw [char_pow,
    show (i:ℝ)*(n/m) = n*i/m by ring])]
  split
  · rename_i h
    simp [he.mpr h]
  · rename_i h
    exact (mul_eq_zero.mp ((geom_sum_mul z m).trans (sub_eq_zero.mpr hb))).resolve_right
      (sub_ne_zero.mpr (mt he.mp h))

theorem subchar {c s : ℕ} (hc : 0 < c) (hs : s ∣ c) (n : ℤ) :
    (∑ z ∈ range c, if s ∣ z then (𝐞 (n*z/(c:ℝ)):ℂ) else 0) =
      if c/s ∣ n.natAbs then ((c/s:ℕ):ℂ) else 0 := by
  have h : 0 < s := Nat.pos_of_dvd_of_pos hs hc
  have hd : 0 < c/s := Nat.div_pos (Nat.le_of_dvd hc hs) h
  rw [← sum_filter,← char_sum n hd]
  symm
  apply sum_bij (fun i _ => i*s)
  · intro i hi
    refine mem_filter.mpr ⟨mem_range.mpr ?_,dvd_mul_left _ _⟩
    exact (Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) h).trans_eq (Nat.div_mul_cancel hs)
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right h he
  · intro j hj
    obtain ⟨hl,hm⟩ := mem_filter.mp hj
    have h₁ := Nat.div_mul_cancel hm
    refine ⟨j/s,mem_range.mpr ?_,h₁⟩
    exact (mul_lt_mul_iff_left₀ h).mp (by rw [h₁,Nat.div_mul_cancel hs]; exact mem_range.mp hl)
  · intro i _
    rw [Nat.cast_div_charZero hs,Nat.cast_mul,show (n:ℝ)*i/(c/s:ℝ) = n*(i*(s:ℝ))/c by field_simp]
end MX50
