import Second19
import Progression19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open Real
open scoped FourierTransform

theorem character_period (u : ℝ) (a : ℤ) :
    (𝐞 (u+a):ℂ) = (𝐞 u:ℂ) := by
  rw [AddChar.map_add_eq_mul,Circle.coe_mul]
  have h : (𝐞 (a:ℝ):ℂ) = 1 := by
    rw [fourierChar_apply]
    push_cast
    rw [show 2*(Real.pi:ℂ)*a*Complex.I = (a:ℂ)*(2*Real.pi*Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I a
  rw [h,mul_one]

theorem actual_root {n q X : ℕ} (hq : 1 < q) (hu : n%q ∈ units q) :
    (q:ℤ) ∣ (n:ℤ)*root X q (n%q)-X := by
  have he : X ≡ n*root X q (n%q) [MOD q] := by
    rw [Nat.ModEq,← Nat.mod_mul_mod]
    exact (root_eq hq (mem_filter.mp hu).2).symm
  simpa only [Nat.cast_mul] using Nat.modEq_iff_dvd.mp he

variable {n X r z q a b : ℤ}
theorem one_phase (h : ℤ) (hq : q ≠ 0) (hb : b ≠ 0)
    (hn : n = b+r*q) (ha : q ∣ n*a-X) (hz : b ∣ q*z-1) :
    ∃ w : ℤ, (h:ℝ)*a/q =
      (h:ℝ)*X/(q*b)-(h:ℝ)*X*z/b+w := by
  obtain ⟨t,ht⟩ := ha
  obtain ⟨s,hs⟩ := hz
  rw [hn] at ht
  have he : b*a - X + X*q*z = q*b*(a*z-s*(t-r*a)) := by
    linear_combination (q*z-1)*(-ht)+q*(t-r*a)*(-hs)
  refine ⟨h*(a*z-s*(t-r*a)),?_⟩
  have hg : (b:ℝ)*a-X+X*q*z=q*b*(a*z-s*(t-r*a)) := by exact_mod_cast he
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp
  linear_combination (h:ℝ)*hg

/-- c = b₁*v = b₂*u, bᵢ = k*jᵢ.  The shift w is q₁+b₁*inv.
The proof needs neither positivity of r nor coprimality of the short axes. -/
theorem join_phase {q₁ q₂ b₁ b₂ c u v inv a₁ a₂ : ℤ}
    (h₁ h₂ : ℤ) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hc : c ≠ 0) (hc₁ : c = b₁*v) (hc₂ : c = b₂*u)
    (hn₁ : n = b₁+r*q₁) (hn₂ : n = b₂+r*q₂)
    (ha₁ : q₁ ∣ n*a₁-X) (ha₂ : q₂ ∣ n*a₂-X)
    (hr : IsCoprime b₂ r) (hi : v ∣ r*inv-1)
    (hz : c ∣ (q₁+b₁*inv)*z-1) :
    (𝐞 ((h₁:ℝ)*a₁/q₁ - (h₂:ℝ)*a₂/q₂):ℂ) =
    (𝐞 ((h₁:ℝ)*X/(q₁*b₁)-(h₂:ℝ)*X/(q₂*b₂) -
       (X:ℝ)*(h₁*v-h₂*u)*z/c):ℂ) := by
  have hb₁ : b₁ ≠ 0 := by intro h; simp [hc₁,h] at hc
  have hb₂ : b₂ ≠ 0 := by intro h; simp [hc₂,h] at hc
  obtain ⟨d,hd⟩ := hz
  obtain ⟨t,ht⟩ := hi
  have hz₁ : b₁ ∣ q₁*z-1 := by
    refine ⟨v*d-inv*z,?_⟩
    rw [hc₁] at hd
    linear_combination hd
  have hz₂ : b₂ ∣ q₂*z-1 := by
    apply hr.dvd_of_dvd_mul_left
    refine ⟨r*u*d-(u*t+1)*z,?_⟩
    have ht' : r*(q₁+b₁*inv)-r*q₂=b₂*(u*t+1) := by
      linear_combination -hn₁+hn₂+b₁*ht-t*hc₁+t*hc₂
    rw [hc₂] at hd
    linear_combination r*hd-z*ht'
  obtain ⟨w,hw⟩ := one_phase h₁ hq₁ hb₁ hn₁ ha₁ hz₁
  obtain ⟨y,hy⟩ := one_phase h₂ hq₂ hb₂ hn₂ ha₂ hz₂
  rw [hw,hy]
  have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  have h₁' : (b₁:ℝ) ≠ 0 := by exact_mod_cast hb₁
  have h₂' : (b₂:ℝ) ≠ 0 := by exact_mod_cast hb₂
  have hv : (c:ℝ) = b₁*v := by exact_mod_cast hc₁
  have hu : (c:ℝ) = b₂*u := by exact_mod_cast hc₂
  have hv' : (h₁:ℝ)*X*z/b₁ = X*(h₁*v)*z/(c:ℝ) := by field_simp; rw [hv]; ring
  have hu' : (h₂:ℝ)*X*z/b₂ = X*(h₂*u)*z/(c:ℝ) := by field_simp; rw [hu]; ring
  rw [hv',hu']
  refine Eq.trans ?_ (character_period _ (w-y))
  congr 2
  push_cast
  ring
end MX19
