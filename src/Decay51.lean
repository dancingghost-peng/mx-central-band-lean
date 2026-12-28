import BothSigns51
import Derivative51
open Finset Filter
noncomputable section
namespace MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50


theorem balance {Q c n F B : ℝ} (hq : 0 < Q) (hc : 0 < c) (hn : 0 ≤ n) (hf : 0 ≤ F)
    (h₀ : F ≤ B*Q) (h₂ : (n/c)^2*F ≤ B/Q) :
    c⁻¹ * F ≤ 4*B * ((c/Q)/(c/Q+n)^2) := by
  have hb := (div_le_div_iff₀ (by positivity : 0 < c^2) hq).mp
    (show n^2*F/c^2 ≤ B/Q from by rw [←div_mul_eq_mul_div,←div_pow]; exact h₂)
  have he : c/Q+n ≠ 0 := by positivity
  rw [←mul_div_assoc,le_div_iff₀ (sq_pos_of_ne_zero he)]
  calc
    _ ≤ c⁻¹*F*(2*(c/Q)^2+2*n^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_nonneg (c/Q-n)]
    _ = 2*c/Q^2*F + (2/c)*(n^2*F) := by field_simp
    _ ≤ 2*c/Q^2*(B*Q) + (2/c)*(B*c^2/Q) :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ (by positivity))
        (mul_le_mul_of_nonneg_left ((le_div_iff₀ hq).mpr hb) (by positivity))
    _ = _ := by field_simp;ring

theorem decay {p : Test} {Q B : ℝ} (hq : 0 < Q) (h₀ : ∀ y, ‖𝓕 p.f y‖ ≤ B*Q)
    (h₂ : derivMass p 2 ≤ B/Q) {c : ℕ} (hc : 0 < c) (l : ℤ) :
    (c:ℝ)⁻¹ * ‖𝓕 p.f (l/c)‖ ≤ 4*B*kern (c/Q) l.natAbs := by
  have he : (l.natAbs:ℝ) = |(l:ℝ)| := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  refine balance hq (by positivity) (by positivity) (norm_nonneg _) (h₀ _) ?_
  have h := (homogeneous p 2 (l/c)).trans h₂
  rwa [Real.norm_eq_abs,abs_div,show |(c:ℝ)| = (c:ℝ) from abs_of_pos (Nat.cast_pos.mpr hc),←he] at h

theorem full (w : Weil42) {p : Test} {Q B : ℝ} (hq : 0 < Q) (hb : 0 ≤ B)
    (h₀ : ∀ y, ‖𝓕 p.f y‖ ≤ B*Q) (h₂ : derivMass p 2 ≤ B/Q)
    {g v : ℕ} (hg : 0 < g) (hv : 0 < v) (u z : ℤ) :
    let c := g*v
    ‖∑' l : ℤ, if l = 0 then 0 else dual23 p g v u z l‖ ≤
      8*B*(c.divisors.card:ℝ)^2*Real.sqrt c := by
  intro c
  have hc : 0 < c := Nat.mul_pos hg hv
  let A := 4*B*c.divisors.card*Real.sqrt c
  have h (l : ℤ) (_ : l ≠ 0) : ‖dual23 p g v u z l‖ ≤
      A*((c.gcd l.natAbs:ℝ)*kern (c/Q) l.natAbs) := by
    rw [dual23,norm_mul,norm_mul,norm_mul,Circle.norm_coe,one_mul,norm_inv,Complex.norm_natCast]
    apply (mul_le_mul (decay hq h₀ h₂ hc l) (signed_weil w hc z l) (norm_nonneg _)
      (mul_nonneg (by positivity) (kpos (by positivity) _))).trans
    unfold A
    exact le_of_eq (by ring)
  exact (both (by positivity) (by unfold A; positivity) hc _ h).2.trans
    (le_of_eq (by unfold A;ring))

end MX51
