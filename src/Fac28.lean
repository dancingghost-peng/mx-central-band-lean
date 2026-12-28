import Contour28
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

open Metric
def facM (s z : ℂ) := outer s * Complex.Gamma (s/2+Complex.I*z) *
  (Complex.Gamma (1-s/2+Complex.I*z))⁻¹
def rawM (T : ℝ) (s : ℂ) (u : ℝ) := facM s u * baseW T u

theorem inv_dd {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) :
    DifferentiableAt ℂ (fun w => (Complex.Gamma (f w))⁻¹) z :=
  (Complex.differentiable_one_div_Gamma _).comp _ h

theorem fac_z {s z : ℂ} (h : 0 < s.re/2 - z.im) : DifferentiableAt ℂ (facM s) z := by
  have e := gamma_diff (z:=s/2+Complex.I*z) (by simpa using h)
  exact ((e.comp z (f:=fun w => s/2+Complex.I*w) (by fun_prop)).const_mul (outer s)).mul
    (inv_dd (z:=z) (f:=fun w => 1-s/2+Complex.I*w) (by fun_prop))

theorem fac_s {s z : ℂ} (h : 0 < s.re/2 - z.im) :
    DifferentiableAt ℂ (fun w => facM w z) s := by
  have e := gamma_diff (z:=s/2+Complex.I*z) (by simpa using h)
  have u : DifferentiableAt ℂ outer s := by
    have hn := Complex.ofReal_ne_zero.mpr (show 2*π ≠ 0 by positivity)
    unfold outer powerPi;simp only [Complex.cpow_def_of_ne_zero hn];fun_prop
  exact (u.mul (e.comp s (f:=fun w => w/2+Complex.I*z) (by fun_prop))).mul
    (inv_dd (f:=fun w => 1-w/2+Complex.I*z) (by fun_prop))

theorem slow_fac {α : Type} {S : Set α} {r : α → ℝ} (s g : α → ℂ)
    {A B a b : ℝ} (ha : 0 < a)
    (ht : ∀ z ∈ S, (s z).re/2 - (g z).im ∈ Set.Icc a b)
    (hm : ∀ z ∈ S, ‖s z‖ ≤ A) (hz : ∀ z ∈ S, ‖g z‖ ≤ B+|r z|) :
    Slow r S (fun z => facM (s z) (g z)) := by
  have hh : Continuous outer := by
    have hn := Complex.ofReal_ne_zero.mpr (show 2*π ≠ 0 by positivity)
    unfold outer powerPi;simp only [Complex.cpow_def_of_ne_zero hn];fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) A).exists_bound_of_continuousOn hh.continuousOn
  have h1 : Slow r S (fun z => outer (s z)) :=
    slow_bdd (C:=C) fun z e => hC _ (by simpa using hm z e)
  have h2 : Slow r S (fun z => Complex.Gamma (s z/2+Complex.I*g z)) :=
    slow_gamma (a:=a) (b:=b) ha fun z e => by simpa only [Complex.add_re,Complex.div_ofNat_re,Complex.I_mul_re,sub_eq_add_neg] using ht z e
  apply (h1.mul h2).mul
  obtain ⟨n,hn⟩ := exists_nat_gt (A+b+1)
  apply slow_recip n (M:=1+b+A) (A:=1+A/2+B) (B:=1)
  · intro z e
    have ⟨h₁,h₂⟩ := ht z e
    have u := (Complex.abs_re_le_norm (s z)).trans (hm z e)
    have ⟨l,v⟩ := abs_le.mp u
    simp only [Complex.add_re,Complex.sub_re,Complex.div_ofNat_re,
      Complex.I_mul_re,Complex.one_re]
    constructor <;> linarith
  · intro z e
    apply (norm_add_le ..).trans
    apply le_trans (add_le_add (norm_sub_le ..) (le_refl _))
    rw [norm_one,norm_div,Complex.norm_ofNat,norm_mul,Complex.norm_I]
    linarith [hm z e,hz z e]

end Spec

end Estimate
end MX19
