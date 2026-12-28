import Det73
import Bound73
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

theorem fs (hh : h ∈ freq w) : 0 < h ∧ h < w :=
  ⟨Nat.pos_of_ne_zero (mem_erase.mp hh).1,mem_range.mp (mem_erase.mp hh).2⟩

theorem sf (h0 : 0 < h) (hh : h < w) : h ∈ freq w :=
  mem_erase.mpr ⟨h0.ne',mem_range.mpr hh⟩

theorem sign_mod (h w : ℕ) : signed w h ≡ (h:ℤ) [ZMOD w] := by
  unfold signed
  split
  · exact Int.ModEq.refl _
  rw [Int.modEq_iff_dvd]
  simp

theorem sign_inj (hh : h ∈ freq w) (hk : k ∈ freq w)
    (he : signed w h = signed w k) : h = k := by
  have := fs hh
  have := fs hk
  unfold signed at he
  split at he <;> split at he <;> omega

theorem unique_right (hu : 0 < U) {l : ℕ} (hk : k ∈ freq (d*V)) (hl : l ∈ freq (d*V))
    (a : det d U V h k = 0) (b : det d U V h l = 0) : k = l := by
  apply sign_inj hk hl
  apply mul_right_cancel₀ (by exact_mod_cast hu.ne' : (U:ℤ) ≠ 0)
  exact (sub_eq_zero.mp a).symm.trans (sub_eq_zero.mp b)

theorem left_dvd (he : det d U V h k = 0) : U ∣ h*V := by
  have hp : (U:ℤ) ∣ (↑(d*U):ℤ) := by exact_mod_cast dvd_mul_left U d
  have hm := ((sign_mod h (d*U)).of_dvd hp).mul_right (V:ℤ)
  rw [show signed (d*U) h * (V:ℤ) = signed (d*V) k * U from sub_eq_zero.mp he,
    Int.modEq_iff_dvd] at hm
  have hh : (U:ℤ) ∣ (h:ℤ)*V := (dvd_sub_left (dvd_mul_left (U:ℤ) _)).mp hm
  exact_mod_cast hh

theorem divide (hu : 0 < U) (he : det d U V h k = 0) :
    U/U.gcd V ∣ h := by
  have hg := Nat.gcd_pos_of_pos_left V hu
  have hf := Nat.coprime_div_gcd_div_gcd hg
  apply hf.dvd_of_dvd_mul_right
  obtain ⟨c,hc⟩ := left_dvd he
  refine ⟨c,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right U V),
    ←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left U V),hc]

theorem scale_freq {a : ℕ} (ha : 0 < a) (hh : h ∈ freq (w*a)) (hd : a ∣ h) :
    ∃ j ∈ freq w, h = j*a := by
  obtain ⟨j,rfl⟩ := hd
  obtain ⟨hl,hr⟩ := fs hh
  rw [mul_comm a] at hl hr
  exact ⟨j,sf (Nat.pos_of_mul_pos_right hl) (Nat.lt_of_mul_lt_mul_right hr),mul_comm ..⟩

theorem near_scale (w j a : ℕ) : nearInt (w*a) (j*a) = nearInt w j * a := by
  unfold nearInt
  rw [←Nat.sub_mul]
  rcases le_total j (w-j) with h1|h2
  · rw [min_eq_left h1,min_eq_left (Nat.mul_le_mul_right _ h1)]
  rw [min_eq_right h2,min_eq_right (Nat.mul_le_mul_right _ h2)]

end MX74
