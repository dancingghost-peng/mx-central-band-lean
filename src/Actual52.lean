import Scale52
import Derivative51
open Finset Filter
noncomputable section
namespace MX52
open MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}


theorem actual (f : Frame H i d) (hi : i ∈ indices H) (htight : Tight H) (a : Joint H i X R j v r) (hX : X < 2*H)
    (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n) {k : ℕ} (hk : k ∈ ks H i r)
    {x : ℤ × ℤ} (hx : x ∈ plane (firstCut H i d)) :
    MX51.Data (physical H i X d j v r x k) (osc H) (Qs d).n := by
  let p := normalized H i X d j v r
  let z := Real.log (k*(j*v):ℕ)
  let N' := ((N H i).n:ℝ)
  let q := ((Qs d).n:ℝ)
  let m := ((M H i).n:ℝ)
  have hq : 0 < q := by unfold q; exact_mod_cast (Qs d).pos
  have hh (y : ℝ) (hy : (physical H i X d j v r x k).f y ≠ 0) :
      (q < 2*y ∧ y ≤ 5*q) ∧ (q < 2*(y+p.step z) ∧ y+p.step z ≤ 5*q) :=
    main_support H i X d j v r x.1 x.2 z y hy
  refine ⟨fun y hy => ⟨by linarith [(hh y hy).1.1], (hh y hy).1.2⟩,?_⟩
  by_cases he : (physical H i X d j v r x k).f = 0
  · exact Or.inl he
  right
  have hu : ∃ y, (physical H i X d j v r x k).f y ≠ 0 := Function.ne_iff.mp he
  obtain ⟨y,hy⟩ := hu
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hh y hy
  have hs : |p.step z/q| ≤ 16 := by
    rw [abs_le,le_div_iff₀ hq,div_le_iff₀ hq]
    constructor <;> linarith
  have hp := (MX50.span hk).1.1
  have hj : 0 < j := by have := a.a.big; omega
  have hv : 0 < v := by have := a.b.big; omega
  have hl : p.left z = (k:ℝ)*j := by
    change Real.exp (Real.log (k*(j*v):ℕ))/v = _
    rw [Real.exp_log (by positivity)]; push_cast; field_simp
  have ht : p.right z = (k:ℝ)*v := by
    change Real.exp (Real.log (k*(j*v):ℕ))/j = _
    rw [Real.exp_log (by positivity)]; push_cast; field_simp
  refine ⟨par (p.left z/N') (r*q/N') (p.step z/q) ((m*x.1/q)/osc H) ((m*x.2/q)/osc H)
    ((x.1*X/q/p.left z)/osc H) ((x.2*X/q/p.right z)/osc H),?_,?_⟩
  · obtain ⟨_,ha,_,hb⟩ := in_plane hx
    rw [hl,ht]
    obtain ⟨h₅,h₆,h₇⟩ := MX52.params f hi htight a.a hX hk ha
    obtain ⟨_,h₈,h₉⟩ := MX52.params f hi htight a.b hX hk hb
    exact par_mem h₅ (phase_r hr) hs h₆ h₈ h₇ h₉
  · intro t
    rw [pulse_eq _ _ _ _ _ _ _ _ _ (lt_of_lt_of_le zero_lt_one (one_osc f))]
    change p.main x.1 x.2 z t = _
    rw [show p.main x.1 x.2 z t = _ from main_wave H i X d j v r x.1 x.2 z t f.location.1]
    change (one.bump ((p.left z+r*t)/N'):ℂ) *
      MX49.wave _ _ _ _ (t/q) ((t+p.step z)/q) = _
    rw [add_div t,show (p.left z+r*t)/N' = p.left z/N'+r*q/N'*(t/q) by
      rw [add_div];congr 1;field_simp]

end MX52
