import Actual51
import Decay51
open Finset Filter
noncomputable section
namespace MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}


def ceiling (H i : ℕ) : ℝ := 20*(K H i).n*(J H i:ℝ)^2
def per (H i : ℕ) : ℝ := 8*T H^3*T H^2*Real.sqrt (ceiling H i)
theorem per_pos (H i : ℕ) : 0 ≤ per H i := by unfold per T; positivity

theorem ceiling_le (f : Frame H i d) (a : Joint H i X R j v r)
    {k : ℕ} (hk : k ∈ ks H i r) :
    ((k*j*v:ℕ):ℝ) ≤ ceiling H i ∧ k*j*v ≤ H^8 := by
  have h : k*j*v ≤ 20*(K H i).n*(J H i)^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (MX50.span hk).1.2 a.a.span.2.2.le)
      a.b.span.2.2.le).trans (by unfold J;apply le_of_eq;ring)
  refine ⟨by unfold ceiling;exact_mod_cast h, h.trans ?_⟩
  have hh : 20 ≤ H^5 := (show 20 ≤ 4^5 by decide).trans (Nat.pow_le_pow_left f.big _)
  have hl : (K H i).n*J H i ≤ H^2 := (scales f).2
  calc
    _ = 20*((K H i).n*J H i)*J H i := by ring
    _ ≤ H^5*H^2*H := Nat.mul_le_mul (Nat.mul_le_mul hh hl) (Jle f)
    _ = _ := by ring

def Uniform (H : ℕ) :=
  500 ≤ T H ∧ ∀ (p : Test) (Q : ℝ), 0 < Q → MX51.Data p (T H) Q →
    derivMass p 2 ≤ T H^3/Q
theorem uniform : ∀ᶠ H : ℕ in atTop, Uniform H := by
  obtain ⟨C,_,h⟩ := mass2
  filter_upwards [growth 0 500,growth 0 C] with H hh hc
  rw [pow_zero,mul_one] at hh hc
  refine ⟨hh,fun p Q hq he => (h p (by linarith) hq he).trans ?_⟩
  rw [show T H^3 = T H*T H^2 by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) hq.le

theorem period (w : Weil42) (f : Frame H i d) (hs : Divs H) (hu : Uniform H)
    (a : Joint H i X R j v r) (hX : X < 2*H) (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n)
    {k : ℕ} (hk : k ∈ ks H i r) {x : ℤ × ℤ} (hx : x ∈ plane (firstCut H i d)) :
    ‖a.other d x k‖ ≤ per H i := by
  have hq : 0 < ((Qs d).n:ℝ) := by exact_mod_cast (Qs d).pos
  have hh := t_one f
  have ht : 0 ≤ T H := by linarith
  have hb : ∀ y, ‖𝓕 (physical H i X d j v r x k).f y‖ ≤ T H^3*(Qs d).n := by
    intro y
    apply (raw_mass f.location.1 _ _ _ _ _).trans
    exact mul_le_mul_of_nonneg_right (hu.1.trans (le_self_pow₀ hh (by decide))) hq.le
  have hm := hu.2 _ _ hq (actual f a hX hr hk hx)
  apply (full w hq (by positivity) hb hm (g:=k*j) (v:=v) (a.lane hk).hb
    (a.lane hk).hv a.inverse.choose (MX50.sign X j v x)).trans
  obtain ⟨hc,hcl⟩ := ceiling_le f a hk
  have hd := hs _ hcl
  unfold per
  gcongr

end MX51
