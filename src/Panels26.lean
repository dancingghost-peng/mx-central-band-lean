import Atlas26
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
variable {q R M H X s P r j : ℕ} {D S : Finset ℕ} {Y Z t ε K B W L E : ℝ}
variable {g : Test} {v w : ℕ → ℂ}

variable {a : Atlas (s*P) ε K B W}
theorem panels (ax : Geometry X P s r H D S Y Z g)
    (hk : Enough H ε K) (hw : 0 ≤ W) (pr : Ready H ε K B W g)
    (jp : PoissonJ) (ig : Integrable (gauss 1)) (waves : Waves a (slack ε H) L E)
    (b : Budget H (slack ε H) L) (he : 0 ≤ E)
    (t x : ℝ) (v : ℕ → ℂ) (l : ℤ) (i : Spectrum (s*P)) :
    ∃ fee, Source X P s r D S Y Z b he (grade i) t (1+|t|+|2*x+t|) v
      (twistR (rightTwist (axisWeight g Y r l) x) t) (a.value t i) fee := by
  rw [twist_both _ ax.d.dom.hy]
  cases i with
  | inl d =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := slots d
    exact Cusp.source (o:=a.cusp d) ax hk hw pr jp ig h₃ h₄ h₁ h₂ (waves.left t d) x v l
  | inr p =>
    obtain ⟨m,u⟩ := p
    have hn := Nat.mul_pos ax.d.dom.hs ax.d.dom.hp
    have hd := Nat.dvd_of_mem_divisors m.property
    have hx := hk.zero
    exact ⟨_,.eis (eisData _ _ hn (recip u) (zeta_height (a.zeta u) hx))
      (Nat.pos_of_mem_divisors m.property) hd (waves.right t u)
      (by positivity) (mul_le_mul_of_nonneg_right (hk.tau _ ax.d.size) (by positivity))⟩

theorem panels_zero (ax : Geometry X P s r H D S Y Z g)
    (hk : Enough H ε K) (hw : 0 ≤ W) (pr : Ready H ε K B W g)
    (jp : PoissonJ) (ig : Integrable (gauss 1)) (waves : Waves a (slack ε H) L E)
    (b : Budget H (slack ε H) L) (he : 0 ≤ E)
    (t : ℝ) (v : ℕ → ℂ) (l : ℤ) (i : Spectrum (s*P)) :
    ∃ fee, Source X P s r D S Y Z b he ((tiles (s*P)).j i) t (freq 0 t)
       (twistL v X t) (twistR (axisWeight g Y r l) t) (a.value t i) fee := by
  have h := panels ax hk hw pr jp ig waves b he t ((0:Plane) 1) (twistL v X t) l i
  rw [twist_both _ ax.d.dom.hy] at h
  rw [twist_axis _ ax.d.dom.hy]
  change ∃ fee, Source _ _ _ _ _ _ _ _ b he (grade i) t (1+|t|+|2*(0:Plane) 1+t|) _ _ _ fee
  simpa only [PiLp.zero_apply,mul_zero,zero_add] using h

end Spec

end Estimate
end MX19
