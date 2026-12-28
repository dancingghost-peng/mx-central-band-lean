import Residue74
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

open MX19.Estimate.Spec
variable {a b : ℤ}

def cost (d : ℕ) (b : ℤ) :=
  (d.divisors.card:ℝ) * Real.sqrt d * Real.sqrt (d.gcd b.natAbs:ℝ)

theorem tight (W : Weil42) (hd : 0 < d) (a b : ℤ) :
    ‖signedKl a b d‖ ≤ cost d b := by
  obtain ⟨x,hx,t,ht⟩ := MX51.lift_pos hd a
  obtain ⟨y,hy,u,hu⟩ := MX51.lift_pos hd b
  rw [MX51.translate hd ht hu]
  apply (W x y d hx hy hd).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let k := d.gcd (x.gcd y)
  have kd : k ∣ d := Nat.gcd_dvd_left _ _
  have ky : k ∣ y := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have kb : k ∣ b.natAbs := by
    rw [←Int.natAbs_natCast (n:=k),Int.natAbs_dvd_natAbs,show b = (y:ℤ)-d*u by linarith]
    exact dvd_sub (by exact_mod_cast ky) (dvd_mul_of_dvd_left (by exact_mod_cast kd) _)
  exact Real.sqrt_le_sqrt (Nat.cast_le.mpr
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b.natAbs hd) (Nat.dvd_gcd kd kb)))

def dual (d U X h : ℕ) : ℤ := signed (d*U) h * Nat.gcdA U d * X
def diff (d X U V h k : ℕ) := dual d U X h - dual d V X k

theorem dual_cancel (hu : U.Coprime d) (X h : ℕ) :
    dual d U X h * U ≡ signed (d*U) h * X [ZMOD d] := by
  rw [dual,show signed (d*U) h * Nat.gcdA U d * X * U =
    signed (d*U) h * X * ((U:ℤ)*Nat.gcdA U d) by ring]
  simpa using (inv hu).mul_left (signed (d*U) h * X)

theorem det_eq (hu : U.Coprime d) (hv : V.Coprime d) (X h k : ℕ) :
    diff d X U V h k * U * V ≡ det d U V h k * X [ZMOD d] := by
  have e := ((dual_cancel hu X h).mul_right (V:ℤ)).sub
    ((dual_cancel hv X k).mul_right (U:ℤ))
  unfold diff det
  convert e using 1 <;> ring

theorem det_dvd (hu : U.Coprime d) (hv : V.Coprime d) (hx : X.Coprime d) (h k : ℕ) :
    d.gcd (diff d X U V h k).natAbs ∣ (det d U V h k).natAbs := by
  let m := d.gcd (diff d X U V h k).natAbs
  have a : m ∣ d := Nat.gcd_dvd_left _ _
  have b : m ∣ (diff d X U V h k).natAbs := Nat.gcd_dvd_right _ _
  have c : (m:ℤ) ∣ diff d X U V h k := by
    rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast];exact b
  have e := (det_eq hu hv X h k).of_dvd (show (m:ℤ) ∣ d by exact_mod_cast a)
  have f : det d U V h k * X ≡ (0:ℤ) * X [ZMOD m] := by
    apply e.symm.trans
    rw [zero_mul,Int.modEq_iff_dvd,zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left c _) _)
  have g := Int.modEq_iff_dvd.mp (cancel (hx.of_dvd_right a) f)
  rw [zero_sub,dvd_neg,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at g
  exact g

theorem simple (hu : U.Coprime d) (hv : V.Coprime d) (hx : X.Coprime d)
    (hne : det d U V h k ≠ 0) :
    cost d (diff d X U V h k) ≤
      (d.divisors.card:ℝ)*√d*√|(det d U V h k:ℝ)| := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  have ht := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (det_dvd hu hv hx h k)
  rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  exact Nat.cast_le.mpr ht

end MX74
