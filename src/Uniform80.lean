import Mass80
import Edge80
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

open MX19 (highFee)
variable {k : ℕ} {E : ℝ}

theorem radius_pos (hr : MX53.Room H) (hm : 0<M) (hl : 0<l) (he : 0<E) :
    0 < radius H M l E := by
  have := hr.pos
  unfold radius;positivity

theorem tail_factor {L D E A : ℝ} (hd : 0<D) (hl : 0<L) (he : 0<E) (ha : 0<A)
    (k : ℕ) (C : ℝ) :
    2*D*((L^20/D)^(k+2)*C)*A*(A/(A*(L^20/D)*E))^k*Z =
      2*C*Z * L^40 * (A/D) / E^k := by
  have hi : A/(A*(L^20/D)*E) = (L^20/D)⁻¹ * E⁻¹ := by field_simp
  rw [hi,mul_pow,inv_pow,inv_pow,pow_add]
  have h := pow_ne_zero k (by positivity : L^20/D ≠ 0)
  field_simp
  <;> ring

theorem uniform (k : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ {M l : ℕ} {E : ℝ}, ∀ hm : 0<M, 0<l → 0<E →
      highFee (MX79.test H M hm) l (radius H M l E) k * Z ≤
        logScale H^41 * ((l:ℝ)/M) / E^k := by
  obtain ⟨C,hc,h⟩ := mass_bound (k+2)
  filter_upwards [MX53.room53,MX76.grow76.eventually (eventually_ge_atTop (2*C*Z))] with H hr hz
  intro M l E hm hl he
  have hu := hr.pos
  have hp := Zpos
  change 2*C*Z ≤ logScale H at hz
  rw [highFee]
  have ha : 0 ≤ ((l:ℝ)/radius H M l E)^k :=
    pow_nonneg (div_nonneg (by positivity) (radius_pos hr hm hl he).le) k
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h hr hm) (Nat.cast_nonneg l)) ha) hp).trans
  rw [radius,tail_factor (by positivity) hu he (by positivity)]
  rw [pow_succ' _ 40]
  gcongr

end MX80

