import Euler54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
open MX19.Estimate.Spec MX52 MX52A

open MX51
def skin (x : ℝ) : ℂ := ((densityQ x * ρ x : ℝ):ℂ)
def sheet (L : ℝ) (z : Dom51) := skin z.2 * MX49.g (L*up z) * char25 (L*(z.1 5 * ρ z.2))
theorem sheet_jets : Jets arena sheet := by
  have hk : IsCompact arena := (isCompact_closedBall _ _).prod isCompact_Icc
  have hc (i : Fin 7) : ContDiff ℝ ∞ (fun z : Dom51 => z.1 i) :=
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have hd : ContDiff ℝ ∞ densityQ := one.bump.contDiff.mul ρ_smooth
  have ha : ContDiff ℝ ∞ (fun z : Dom51 => skin z.2) :=
    (Complex.ofRealCLM.contDiff.comp (hd.mul ρ_smooth)).comp contDiff_snd
  have h₁ : ContDiff ℝ ∞ up := (hc 3).mul (ρ_smooth.comp contDiff_snd)
  exact ((Jets.fixed hk ha).mul (Jets.osc hk h₁ (schwartz_line MX49.g))).mul
    (Jets.osc hk ((hc 5).mul (ρ_smooth.comp contDiff_snd)) char_line)

def kernel (u v x : ℝ) := skin x * MX49.g (u*ρ x) * char25 (v*ρ x)
def SmoothOne (g : ℝ → ℂ) (D : ℝ) :=
  ContDiff ℝ ∞ g ∧ ∀ x ∈ Set.Icc (0:ℝ) 5, ‖g x‖ ≤ D ∧ ‖deriv g x‖ ≤ D
def Regular (H : ℕ) := ∀ u v : ℝ, |u/MX52.osc H| ≤ 16 → |v/MX52.osc H| ≤ 16 →
    SmoothOne (kernel u v) (T H)

theorem regular : ∀ᶠ H in atTop, Regular H := by
  obtain ⟨C,hc,h⟩ := sheet_jets.2 1
  obtain ⟨A,ha,g⟩ := sheet_jets.2 0
  have hθ : 0 < 1/10000-θ := by unfold θ β;norm_num
  filter_upwards [eventually_ge_atTop 2,
    ((tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (A+C))] with H hh hH
  have hp : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have hl : 1 ≤ MX52.osc H := Real.one_le_rpow hp (by unfold θ β; norm_num)
  have hl' := zero_lt_one.trans_le hl
  have h₀ : (A+C)*MX52.osc H ≤ T H := by
    change A+C ≤ (H:ℝ)^(1/10000-θ) at hH
    rw [Real.rpow_sub (by linarith : 0 < (H:ℝ))] at hH
    exact (le_div_iff₀ hl').mp hH
  intro u v hu hv
  let a := par 0 0 0 (u/MX52.osc H) 0 (v/MX52.osc H) 0
  have hs := sheet_jets.1 (MX52.osc H)
  have he : kernel u v = fun t => sheet (MX52.osc H) (a,t) := by
    funext t
    simp [sheet,kernel,up,a,par,show MX52.osc H*(u/MX52.osc H*ρ t) = u*ρ t by field_simp,
      show MX52.osc H*(v/MX52.osc H*ρ t) = v*ρ t by field_simp]
  rw [he]
  refine ⟨hs.comp (contDiff_const.prodMk contDiff_id),?_⟩
  intro x hx
  have hr : (a,x) ∈ arena := ⟨par_mem (by norm_num) (by norm_num) (by norm_num) hu
    (by norm_num) hv (by norm_num),hx⟩
  have h₁ := (restrict_deriv hs a x 1).trans (h _ hl _ hr)
  have h₂ := (restrict_deriv hs a x 0).trans (g _ hl _ hr)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_zero,
    iteratedDeriv_one,pow_one,pow_zero] at h₁ h₂
  constructor <;> nlinarith

end MX54
