import Slow28
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open scoped Topology
variable {α : Type} {r : α → ℝ} {S : Set α} {f : α → ℂ}
theorem gamma_bdd {z : ℂ} (h : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral h,Complex.GammaIntegral,Real.Gamma_eq_integral h]
  apply norm_integral_le_of_norm_le (Real.GammaIntegral_convergent h)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.sub_re,Complex.one_re]

theorem slow_gamma {a b : ℝ} (ha : 0 < a) (h : ∀ z ∈ S, (f z).re ∈ Set.Icc a b) :
    Slow r S (fun z => Complex.Gamma (f z)) := by
  have hc : ContinuousOn Real.Gamma (Set.Icc a b) := by
    intro x hx
    exact (((Complex.continuous_re.continuousAt.comp
      (gamma_diff (show 0 < (x:ℂ).re from ha.trans_le hx.1)).continuousAt).comp
      Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact slow_bdd (C:=C) fun z hz =>
    (gamma_bdd (ha.trans_le (h z hz).1)).trans
      ((Real.le_norm_self _).trans (hC _ (h z hz)))

theorem long_ratio {d : ℝ} (M : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℂ) (b : ℝ), d ≤ z.re → d ≤ b → b ≤ M →
      ‖Complex.Gamma z‖ ≤ C*‖Complex.Gamma (z+b)‖ := by
  have h : ContinuousOn (fun b : ℝ => (Complex.Gamma b)⁻¹) (Set.Icc d M) := by
    intro x hx
    have hp : 0 < (x:ℂ).re := hd.trans_le hx.1
    have hc := Complex.continuousAt_Gamma (x:ℂ) (fun m hm => by rw [hm] at hp; simp at hp;exact (Nat.cast_nonneg m).not_gt hp)
    exact ((hc.comp Complex.continuous_ofReal.continuousAt).inv₀
      (Complex.Gamma_ne_zero_of_re_pos hp)).continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  refine ⟨max 0 (betaCost d * K),le_max_left ..,?_⟩
  intro z b hz hb hb'
  have hp : 0 < (b:ℂ).re := hd.trans_le hb
  have he := Complex.Gamma_mul_Gamma_eq_betaIntegral (hd.trans_le hz) hp
  have he' : Complex.Gamma z = Complex.Gamma (z+b)*Complex.betaIntegral z b*(Complex.Gamma b)⁻¹ := by
    rw [← he,mul_inv_cancel_right₀ (Complex.Gamma_ne_zero_of_re_pos hp)]
  rw [he',norm_mul,norm_mul,mul_assoc,mul_comm ‖Complex.Gamma _‖]
  have hm := beta_mono hd hz (show d ≤ (b:ℂ).re from hb)
  exact mul_le_mul_of_nonneg_right ((mul_le_mul hm (hK b ⟨hb,hb'⟩) (norm_nonneg _)
    ((norm_nonneg _).trans hm)).trans (le_max_right ..)) (norm_nonneg _)


theorem inverse_half {z : ℂ} (hz : z.re = 1/2) :
    ‖(Complex.Gamma z)⁻¹‖ ≤ Real.exp (π*|z.im|) := by
  have h := half z hz
  have hm : Real.cosh (π*z.im) ≤ Real.exp (π*|z.im|) := by
    rw [show π*|z.im|=|π*z.im| by rw [abs_mul,abs_of_pos Real.pi_pos],
      ← Real.cosh_abs (π*z.im),Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -|π*z.im| ≤ |π*z.im| from
        neg_le_self (abs_nonneg _))]
  rw [norm_inv]
  apply le_of_sq_le_sq _ (by positivity)
  rw [inv_pow,inv_le_iff_one_le_mul₀ (pow_pos (norm_pos_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by rw [hz];norm_num))) _)]
  apply le_trans (b:=π) (by linarith [Real.two_le_pi])
  rw [mul_comm (_ ^ 2) (‖Complex.Gamma z‖ ^ 2)]
  apply le_trans (le_of_eq h.symm)
  exact mul_le_mul_of_nonneg_left (hm.trans (le_self_pow₀
    (Real.one_le_exp (by positivity)) (by decide : (2:ℕ) ≠ 0))) (sq_nonneg _)

theorem slow_recip (n : ℕ) {M A B : ℝ}
    (h : ∀ z ∈ S, 1 ≤ (f z).re+n ∧ (f z).re ≤ M)
    (l : ∀ z ∈ S, ‖f z‖ ≤ A+B*|r z|) :
    Slow r S (fun z => (Complex.Gamma (f z))⁻¹) := by
  induction n generalizing M A f with
  | zero =>
    obtain ⟨C,hC,hR⟩ := long_ratio M (by norm_num : (0:ℝ)<1/2)
    refine ⟨C*Real.exp (π*A),π*|B|,by positivity,by positivity,?_⟩
    intro z hz
    have hh := h z hz
    simp only [Nat.cast_zero,add_zero] at hh
    let w := f z-↑((f z).re-1/2:ℝ)
    have e : w.re = 1/2 := by simp [w]
    have b := hR w ((f z).re-1/2) e.ge (by linarith [hh.1]) (by linarith [hh.2])
    rw [show w+↑((f z).re-1/2:ℝ)=f z by unfold w;ring] at b
    have hp := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos
      (show 0 < w.re by rw [e];norm_num))
    have hq := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (zero_lt_one.trans_le hh.1))
    have g : ‖(Complex.Gamma (f z))⁻¹‖ ≤ C*‖(Complex.Gamma w)⁻¹‖ := by
      rw [norm_inv,norm_inv,← div_eq_mul_inv,← one_div,div_le_div_iff₀ hq hp,one_mul]
      exact b
    rw [mul_assoc,← Real.exp_add,show π*A+π*|B| *|r z| = π*(A+|B| *|r z|) by ring]
    apply g.trans
    apply mul_le_mul_of_nonneg_left ((inverse_half e).trans (Real.exp_le_exp.mpr _)) hC
    rw [show w.im = (f z).im by simp [w]]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans ((l z hz).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))))) Real.pi_pos.le
  | succ n ih =>
    have a : Slow r S (fun z => (Complex.Gamma (f z+1))⁻¹) := by
      apply ih (f:=fun z => f z+1) (M:=M+1) (A:=A+1)
      · intro z hz;have ⟨u,v⟩ := h z hz;push_cast at u;simp;constructor <;> linarith
      · intro z hz
        exact (norm_add_le ..).trans (by rw [norm_one];linarith [l z hz])
    simpa only [← Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one] using
      (slow_linear l).mul a

end Spec

end Estimate
end MX19
