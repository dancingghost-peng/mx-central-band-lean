import Set81
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

variable {x y : Trip}
theorem ng_red (h : Row X N b q d S U x) :
    ¬ x.1 ∣ (gap q d x.1 x.2.1).natAbs := by
  intro ha
  have hx : (x.1:ℤ) ∣ gap q d x.1 x.2.1 := by
    rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast];exact ha
  have hi := dvd_mul_of_dvd_right hx (q.gcd d:ℤ)
  rw [←id_gap h.eq] at hi
  have he : (x.1:ℤ) ∣ (x.2.1:ℤ) := by
    simpa using dvd_sub (dvd_refl (x.1:ℤ)) hi
  exact h.ne ((Nat.prime_dvd_prime_iff_eq h.red h.blue).mp (by exact_mod_cast he))

theorem ng_blue (h : Row X N b q d S U x) :
    ¬ x.2.1 ∣ (gap q d x.1 x.2.1).natAbs := by
  intro ha
  have hx : (x.2.1:ℤ) ∣ gap q d x.1 x.2.1 := by
    rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast];exact ha
  have hi := dvd_mul_of_dvd_right hx (q.gcd d:ℤ)
  rw [←id_gap h.eq] at hi
  have he : (x.2.1:ℤ) ∣ (x.1:ℤ) := by
    simpa using dvd_add hi (dvd_refl (x.2.1:ℤ))
  exact h.ne.symm ((Nat.prime_dvd_prime_iff_eq h.blue h.red).mp (by exact_mod_cast he))

theorem collision_abs (hz : delta81 q d x y = 0) :
    x.2.2.natAbs*(gap q d x.1 x.2.1).natAbs*y.1*y.2.1 =
      y.2.2.natAbs*(gap q d y.1 y.2.1).natAbs*x.1*x.2.1 := by
  rw [delta81,MX80.det,sub_eq_zero] at hz
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs hz

theorem red_div (h : Row X N b q d S U x) (k : Row X N b q d S U y)
    (hz : delta81 q d x y = 0) (hne : x.1 ≠ y.1) : x.1 ∣ x.2.2.natAbs := by
  have ha : x.1 ∣ x.2.2.natAbs*(gap q d x.1 x.2.1).natAbs*y.1*y.2.1 := by
    rw [collision_abs hz];exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  rcases h.red.dvd_mul.mp ha with hb|hb
  · rcases h.red.dvd_mul.mp hb with hc|hc
    · exact (h.red.dvd_mul.mp hc).resolve_right (ng_red h)
    exact (hne ((Nat.prime_dvd_prime_iff_eq h.red k.red).mp hc)).elim
  have he := (Nat.prime_dvd_prime_iff_eq h.red k.blue).mp hb
  exact (k.rb.blue (he ▸ h.rb.red)).elim

theorem blue_div (h : Row X N b q d S U x) (k : Row X N b q d S U y)
    (hz : delta81 q d x y = 0) (hne : x.2.1 ≠ y.2.1) : x.2.1 ∣ x.2.2.natAbs := by
  have ha : x.2.1 ∣ x.2.2.natAbs*(gap q d x.1 x.2.1).natAbs*y.1*y.2.1 := by
    rw [collision_abs hz];exact dvd_mul_left ..
  rcases h.blue.dvd_mul.mp ha with hb|hb
  · rcases h.blue.dvd_mul.mp hb with hc|hc
    · exact (h.blue.dvd_mul.mp hc).resolve_right (ng_blue h)
    have he := (Nat.prime_dvd_prime_iff_eq h.blue k.red).mp hc
    exact (h.rb.blue (he.symm ▸ k.rb.red)).elim
  exact (hne ((Nat.prime_dvd_prime_iff_eq h.blue k.blue).mp hb)).elim

end MX81

