import Main49
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

open Real FourierTransform MeasureTheory
theorem fourier_box {f : ℝ → ℂ} {B C : ℝ} (h : 0 ≤ B)
    (hf : ∀ y, ‖f y‖ ≤ C) (ho : ∀ y, f y ≠ 0 → y ∈ Set.Icc 0 B) (x : ℝ) :
    ‖𝓕 f x‖ ≤ C*B := by
  rw [Real.fourier_real_eq,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=Set.Icc 0 B) (by
      intro y hy
      rw [not_not.mp (mt (ho y) hy),smul_zero])]
  apply (norm_setIntegral_le_of_norm_le_const (C:=C) (by simp) ?_).trans
  · simp [Real.volume_real_Icc,h]
  intro y _
  simp only [Circle.smul_def,smul_eq_mul,norm_mul,Circle.norm_coe,one_mul]
  exact hf y
theorem shape_le (s : MX48.Scale) (z : ℝ) : ‖(s.bump z:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg s.bump.nonneg]
  exact s.bump.le_one
theorem g_le (t : ℝ) : ‖MX49.g t‖ ≤ 5 := by
  change ‖𝓕 one.test.f t‖ ≤ _
  apply (fourier_box (B:=5) (C:=1) (by norm_num) (shape_le one) ?_ t).trans (by norm_num)
  intro y hy
  have h := q_window one y (by simpa [MX48.Scale.test] using hy)
  simp [one] at h
  exact ⟨by linarith,h.2⟩
theorem density_le (t : ℝ) : ‖(densityQ t:ℂ)‖ ≤ 2 := by
  by_cases h : one.bump t = 0
  · simp [densityQ,h]
  have ht := (q_window one t h).1
  simp [one] at ht
  have hp : 0 < t := by linarith
  have he : ρ t = t⁻¹ := by
    rw [ρ,inv_exact ht.le]; field_simp
  rw [densityQ,Complex.ofReal_mul,norm_mul,he,Complex.norm_real t⁻¹,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp)]
  exact (mul_le_mul_of_nonneg_right (shape_le _ _) (by positivity)).trans (by
    rw [one_mul,inv_le_iff_one_le_mul₀ hp]; linarith)
theorem wave_le (u v T V y z : ℝ) : ‖wave u v T V y z‖ ≤ 100 := by
  have hc (x : ℝ) : ‖gc x‖ ≤ 5 := by
    change ‖star (MX49.g x)‖ ≤ _
    rw [norm_star]; exact g_le _
  simp only [MX49.wave,Complex.ofReal_mul,char25,norm_mul,Circle.norm_coe,mul_one]
  apply le_trans (b:=(2:ℝ)*2*5*5) _ (by norm_num)
  gcongr
  · exact density_le _
  · exact density_le _
  · exact g_le _
  · exact hc _
theorem raw_mass {H i X d j v : ℕ} (hd : 4 ≤ (Qs d).n) (r l l' : ℤ) (z t : ℝ) :
    ‖𝓕 ((normalized H i X d j v r).test l l' z).f t‖ ≤ 500*(Qs d).n := by
  apply (fourier_box (B:=5*(Qs d).n) (C:=100) (by positivity) ?_ ?_ t).trans (by linarith)
  · intro y
    rw [Profiles23.test]
    dsimp only
    rw [main_wave _ _ _ _ _ _ _ _ _ _ _ hd,norm_mul]
    exact (mul_le_mul (shape_le _ _) (wave_le ..) (norm_nonneg _) zero_le_one).trans (by norm_num)
  · intro y hy
    have ht := (main_support H i X d j v r l l' z y hy).1
    exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (Qs d).n],ht.2⟩
end MX50
