import Poisson59
import Decay52
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open MX48 MX49 MX50
abbrev Param := Fin 8 → ℝ
abbrev Dom51 := Param × ℝ
def arena := (Metric.closedBall (0:Param) 64) ×ˢ Set.Icc (0:ℝ) 5
def amp (z : Dom51) : ℂ := ((one.bump (z.1 0+z.1 1*z.2):ℂ) *
    ((densityQ z.2 * densityQ (z.1 7*z.2+z.1 2):ℝ):ℂ))
def up (z : Dom51) := z.1 3 * ρ z.2
def vp (z : Dom51) := z.1 4 * ρ (z.1 7*z.2+z.1 2)
def turn (z : Dom51) := z.1 5 * ρ z.2 - z.1 6 * ρ (z.1 7*z.2+z.1 2)
def pulse (L : ℝ) (z : Dom51) :=
  amp z * MX49.g (L*up z) * MX49.gc (L*vp z) * char25 (L*turn z)
theorem jets : Jets arena pulse := by
  have hk : IsCompact arena := (isCompact_closedBall _ _).prod isCompact_Icc
  have hc (i : Fin 8) : ContDiff ℝ ∞ (fun z : Dom51 => z.1 i) :=
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have hd : ContDiff ℝ ∞ densityQ := one.bump.contDiff.mul ρ_smooth
  have he : ContDiff ℝ ∞ (fun z : Dom51 => z.1 7*z.2 + z.1 2) := ((hc 7).mul contDiff_snd).add (hc 2)
  have ha : ContDiff ℝ ∞ amp := (Complex.ofRealCLM.contDiff.comp
    (one.bump.contDiff.comp ((hc 0).add ((hc 1).mul contDiff_snd)))).mul
      (Complex.ofRealCLM.contDiff.comp ((hd.comp contDiff_snd).mul (hd.comp he)))
  have h₁ : ContDiff ℝ ∞ up := (hc 3).mul (ρ_smooth.comp contDiff_snd)
  have h₂ : ContDiff ℝ ∞ vp := (hc 4).mul (ρ_smooth.comp he)
  have h₃ : ContDiff ℝ ∞ turn := ((hc 5).mul (ρ_smooth.comp contDiff_snd)).sub
    ((hc 6).mul (ρ_smooth.comp he))
  exact (((Jets.fixed hk ha).mul (Jets.osc hk h₁ (schwartz_line MX49.g))).mul
    (Jets.osc hk h₂ (schwartz_line MX49.gc))).mul (Jets.osc hk h₃ char_line)

def par (a b d w u v s t : ℝ) : Param := ![a,b,d,u,v,s,t,w]
theorem par_mem {a b d w u v s t : ℝ} (ha : |a| ≤ 64) (hb : |b| ≤ 64)
    (hw : |w| ≤ 64) (hd : |d| ≤ 64) (hu : |u| ≤ 64) (hv : |v| ≤ 64) (hs : |s| ≤ 64) (ht : |t| ≤ 64) :
    par a b d w u v s t ∈ Metric.closedBall (0:Param) 64 := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 64)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i <;> simp [par,hw,ha,hb,hd,hu,hv,hs,ht]

theorem pulse_eq (a b d w u v s t x L : ℝ) (hl : 0 < L) :
    pulse L (par a b d w (u/L) (v/L) (s/L) (t/L),x) =
    (one.bump (a+b*x):ℂ) * MX49.wave u v s t x (w*x+d) := by
  simp [pulse,up,vp,amp,turn,par,MX49.wave]
  rw [show L*(u/L*ρ x) = u*ρ x by field_simp,
      show L*(v/L*ρ (w*x+d)) = v*ρ (w*x+d) by field_simp,
      show L*(s/L*ρ x-t/L*ρ (w*x+d)) = s*ρ x-t*ρ (w*x+d) by field_simp]
  ring

def PulseData (p : Test) (L Q : ℝ) : Prop :=
  (∀ y, p.f y ≠ 0 → y ∈ Set.Icc 0 (5*Q)) ∧
  (p.f = 0 ∨ ∃ a ∈ Metric.closedBall (0:Param) 64, ∀ y, p.f y = pulse L (a,y/Q))

theorem scaled (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Test) {L Q : ℝ}, 1 ≤ L → 0 < Q →
    PulseData p L Q → ∀ y ∈ Set.Icc (0:ℝ) (5*Q),
      ‖iteratedDeriv n p.f y‖ ≤ Q⁻¹^n * (C*L^n) := by
  obtain ⟨C,hc,h⟩ := jets.2 n
  refine ⟨C,hc,?_⟩
  intro p L Q hl hq he y hy
  have hL : 0 < L := by linarith
  rcases he.2 with hz|⟨a,ha,hm⟩
  · rw [hz,iteratedDeriv_const_zero,norm_zero]; positivity
  let g (t : ℝ) := pulse L (a,t)
  have hg : ContDiff ℝ ∞ g := (jets.1 L).comp (contDiff_const.prodMk contDiff_id)
  have hf : p.f = fun y => g (Q⁻¹*y) := by
    funext t; rw [hm,div_eq_inv_mul]
  have hx : (a,Q⁻¹*y) ∈ arena := by
    obtain ⟨h₁,h₂⟩ := hy
    refine ⟨ha,?_,?_⟩
    · exact mul_nonneg (by positivity) h₁
    · rw [←div_eq_inv_mul,div_le_iff₀ hq]; exact h₂
  rw [hf,iteratedDeriv_comp_const_smul (hg.of_le (by exact WithTop.coe_le_coe.mpr le_top)),
    norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ Q⁻¹^n),←norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact mul_le_mul_of_nonneg_left ((restrict_deriv (jets.1 L) a _ n).trans
    (h L hl _ hx)) (by positivity)

theorem line_mass (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Test) {L Q : ℝ}, 1 ≤ L → 0 < Q →
    PulseData p L Q → derivMass p n ≤ C*Q*(Q⁻¹^n*L^n) := by
  obtain ⟨C,hc,h⟩ := scaled n
  refine ⟨5*C,by positivity,?_⟩
  intro p L Q hl hq hp
  have hs : tsupport p.f ⊆ Set.Icc 0 (5*Q) := closure_minimal (fun _ hy => hp.1 _ hy) isClosed_Icc
  have he : ((Test.diff^[n]) p).f = iteratedDeriv n p.f := by
    have hi : (Test.diff^[n]) p = diffN p n := by
      clear h
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl
    rw [hi,dn]
  rw [derivMass,he,←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Icc 0 (5*Q))
    (by intro y hy; rw [image_eq_zero_of_notMem_tsupport (fun he => hy (hs (dsupp p n he))),norm_zero])]
  have hh : ∀ y ∈ Set.Icc (0:ℝ) (5*Q), ‖‖iteratedDeriv n p.f y‖‖ ≤ Q⁻¹^n * (C*L^n) :=
    fun y hy => by rw [norm_norm];exact h p hl hq hp y hy
  apply (le_abs_self _).trans
  rw [←Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hh).trans
  rw [Real.volume_real_Icc,sub_zero,max_eq_left (by positivity)]
  exact le_of_eq (by ring)



end MX59
