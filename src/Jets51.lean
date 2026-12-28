import End50
open Finset Filter
noncomputable section
namespace MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50


open scoped SchwartzMap
abbrev Param := Fin 7 → ℝ
abbrev Dom51 := Param × ℝ
def arena := (Metric.closedBall (0:Param) 16) ×ˢ Set.Icc (0:ℝ) 5
def amp (z : Dom51) : ℂ := ((one.bump (z.1 0+z.1 1*z.2):ℂ) *
    ((densityQ z.2 * densityQ (z.2+z.1 2):ℝ):ℂ))
def up (z : Dom51) := z.1 3 * ρ z.2
def vp (z : Dom51) := z.1 4 * ρ (z.2+z.1 2)
def turn (z : Dom51) := z.1 5 * ρ z.2 - z.1 6 * ρ (z.2+z.1 2)
def pulse (L : ℝ) (z : Dom51) :=
  amp z * MX49.g (L*up z) * MX49.gc (L*vp z) * char25 (L*turn z)
theorem jets : Jets arena pulse := by
  have hk : IsCompact arena := (isCompact_closedBall _ _).prod isCompact_Icc
  have hc (i : Fin 7) : ContDiff ℝ ∞ (fun z : Dom51 => z.1 i) :=
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have hd : ContDiff ℝ ∞ densityQ := one.bump.contDiff.mul ρ_smooth
  have he : ContDiff ℝ ∞ (fun z : Dom51 => z.2 + z.1 2) := contDiff_snd.add (hc 2)
  have ha : ContDiff ℝ ∞ amp := (Complex.ofRealCLM.contDiff.comp
    (one.bump.contDiff.comp ((hc 0).add ((hc 1).mul contDiff_snd)))).mul
      (Complex.ofRealCLM.contDiff.comp ((hd.comp contDiff_snd).mul (hd.comp he)))
  have h₁ : ContDiff ℝ ∞ up := (hc 3).mul (ρ_smooth.comp contDiff_snd)
  have h₂ : ContDiff ℝ ∞ vp := (hc 4).mul (ρ_smooth.comp he)
  have h₃ : ContDiff ℝ ∞ turn := ((hc 5).mul (ρ_smooth.comp contDiff_snd)).sub
    ((hc 6).mul (ρ_smooth.comp he))
  exact (((Jets.fixed hk ha).mul (Jets.osc hk h₁ (schwartz_line MX49.g))).mul
    (Jets.osc hk h₂ (schwartz_line MX49.gc))).mul (Jets.osc hk h₃ char_line)

def par (a b d u v s t : ℝ) : Param := ![a,b,d,u,v,s,t]
theorem par_mem {a b d u v s t : ℝ} (ha : |a| ≤ 16) (hb : |b| ≤ 16)
    (hd : |d| ≤ 16) (hu : |u| ≤ 16) (hv : |v| ≤ 16) (hs : |s| ≤ 16) (ht : |t| ≤ 16) :
    par a b d u v s t ∈ Metric.closedBall (0:Param) 16 := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 16)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i <;> simp [par,ha,hb,hd,hu,hv,hs,ht]

theorem pulse_eq (a b d u v s t x L : ℝ) (hl : 0 < L) :
    pulse L (par a b d (u/L) (v/L) (s/L) (t/L),x) =
    (one.bump (a+b*x):ℂ) * MX49.wave u v s t x (x+d) := by
  simp [pulse,up,vp,amp,turn,par,MX49.wave]
  rw [show L*(u/L*ρ x) = u*ρ x by field_simp,
      show L*(v/L*ρ (x+d)) = v*ρ (x+d) by field_simp,
      show L*(s/L*ρ x-t/L*ρ (x+d)) = s*ρ x-t*ρ (x+d) by field_simp]
  ring

end MX51
